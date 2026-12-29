use proc_macro::TokenStream;
use proc_macro_crate::{FoundCrate, crate_name};
use proc_macro2::{Span, TokenStream as Tokens};
use quote::quote;
use syn::{
    Data, DeriveInput, Error, Fields, LitStr, Type, ext::IdentExt, parse_macro_input, parse_quote,
};

/// Derive a typed Verdict identifier from a one-field tuple struct.
#[proc_macro_derive(VerdictId, attributes(verdict))]
pub fn derive_id(input: TokenStream) -> TokenStream {
    expand_id(parse_macro_input!(input as DeriveInput))
        .unwrap_or_else(Error::into_compile_error)
        .into()
}

/// Decode a named struct by matching its fields to projected binding names.
#[proc_macro_derive(VerdictRow, attributes(verdict))]
pub fn derive_row(input: TokenStream) -> TokenStream {
    expand_row(parse_macro_input!(input as DeriveInput))
        .unwrap_or_else(Error::into_compile_error)
        .into()
}

fn expand_id(input: DeriveInput) -> syn::Result<Tokens> {
    let sdk = sdk_path()?;
    let entity = entity_attribute(&input)?;
    let Data::Struct(data) = &input.data else {
        return Err(Error::new_spanned(
            &input.ident,
            "VerdictId requires a tuple struct",
        ));
    };
    let Fields::Unnamed(fields) = &data.fields else {
        return Err(Error::new_spanned(
            &input.ident,
            "VerdictId requires a tuple struct",
        ));
    };
    if fields.unnamed.len() != 1 {
        return Err(Error::new_spanned(
            fields,
            "VerdictId requires exactly one field",
        ));
    }
    let name = &input.ident;
    let field = &fields.unnamed[0].ty;
    let (impl_generics, ty_generics, where_clause) = input.generics.split_for_impl();
    let (entity_id, decode) = match field {
        Type::Reference(reference)
            if reference.mutability.is_none() && final_type(&reference.elem, "str") =>
        {
            let Some(lifetime) = &reference.lifetime else {
                return Err(Error::new_spanned(
                    field,
                    "A borrowed identifier field needs a lifetime",
                ));
            };
            let mut generics = input.generics.clone();
            generics.params.insert(0, parse_quote!('__verdict_row));
            generics
                .make_where_clause()
                .predicates
                .push(parse_quote!('__verdict_row: #lifetime));
            let (row_impl, _, row_where) = generics.split_for_impl();
            (
                quote!(::std::borrow::Cow::Borrowed(self.0)),
                quote! {
                    impl #row_impl #sdk::FromVerdictTerm<'__verdict_row> for #name #ty_generics #row_where {
                        fn from_verdict_term(value: &'__verdict_row #sdk::GroundTerm) -> ::core::result::Result<Self, #sdk::RowError> {
                            match value {
                                #sdk::GroundTerm::Identity { type_name, id } if type_name == #entity =>
                                    ::core::result::Result::Ok(Self(id.as_str())),
                                _ => ::core::result::Result::Err(#sdk::RowError::new(
                                    ::std::format!("Expected an identity of type {}", #entity)
                                )),
                            }
                        }
                    }
                },
            )
        }
        Type::Path(_) if final_type(field, "String") || final_type(field, "Uuid") => {
            let is_uuid = final_type(field, "Uuid");
            let entity_id = if is_uuid {
                quote!(::std::borrow::Cow::Owned(self.0.to_string()))
            } else {
                quote!(::std::borrow::Cow::Borrowed(self.0.as_str()))
            };
            let field_value = if is_uuid {
                quote! {
                    value.id.parse::<#field>().map_err(|error| #sdk::RowError::new(error.to_string()))?
                }
            } else {
                quote!(value.id)
            };
            (
                entity_id,
                quote! {
                    impl #impl_generics ::core::convert::TryFrom<#sdk::Identity> for #name #ty_generics #where_clause {
                        type Error = #sdk::RowError;

                        fn try_from(value: #sdk::Identity) -> ::core::result::Result<Self, Self::Error> {
                            if value.type_name != #entity {
                                return ::core::result::Result::Err(#sdk::RowError::new(
                                    ::std::format!("Expected an identity of type {}", #entity)
                                ));
                            }
                            ::core::result::Result::Ok(Self(#field_value))
                        }
                    }
                },
            )
        }
        _ => {
            return Err(Error::new_spanned(
                field,
                "VerdictId expects String, &str, or Uuid",
            ));
        }
    };
    Ok(quote! {
        impl #impl_generics #sdk::VerdictId for #name #ty_generics #where_clause {
            fn entity_type(&self) -> &'static str { #entity }
            fn entity_id(&self) -> ::std::borrow::Cow<'_, str> { #entity_id }
        }

        #decode
    })
}

fn expand_row(input: DeriveInput) -> syn::Result<Tokens> {
    let sdk = sdk_path()?;
    let Data::Struct(data) = &input.data else {
        return Err(Error::new_spanned(
            &input.ident,
            "VerdictRow requires a named-field struct",
        ));
    };
    let Fields::Named(fields) = &data.fields else {
        return Err(Error::new_spanned(
            &input.ident,
            "VerdictRow requires named fields",
        ));
    };
    let name = &input.ident;
    let mut generics = input.generics.clone();
    generics.params.insert(0, parse_quote!('__verdict_row));
    let mut initializers = Vec::new();
    for field in &fields.named {
        let Some(field_name) = &field.ident else {
            return Err(Error::new_spanned(
                field,
                "VerdictRow requires named fields",
            ));
        };
        let target = &field.ty;
        let mut binding = None;
        let mut source = None;
        for attribute in field.attrs.iter().filter(|a| a.path().is_ident("verdict")) {
            attribute.parse_nested_meta(|meta| {
                if meta.path.is_ident("rename") && binding.is_none() {
                    binding = Some(meta.value()?.parse::<LitStr>()?);
                } else if meta.path.is_ident("try_from") && source.is_none() {
                    source = Some(meta.value()?.parse::<LitStr>()?.parse::<Type>()?);
                } else {
                    return Err(meta.error("Expected a single rename or try_from"));
                }
                Ok(())
            })?;
        }
        let binding = binding
            .unwrap_or_else(|| LitStr::new(&field_name.unraw().to_string(), field_name.span()));
        let predicates = &mut generics.make_where_clause().predicates;
        let value = if let Some(source) = source {
            predicates.push(parse_quote!(#source: #sdk::FromVerdictTerm<'__verdict_row>));
            predicates.push(parse_quote!(#target: ::core::convert::TryFrom<#source>));
            predicates.push(parse_quote!(<#target as ::core::convert::TryFrom<#source>>::Error: ::core::fmt::Display));
            quote! {
                <#target as ::core::convert::TryFrom<#source>>::try_from(
                    #sdk::decode_binding::<#source>(row, #binding)?
                ).map_err(|error| #sdk::RowError::at(#binding, error.to_string()))?
            }
        } else {
            predicates.push(parse_quote!(#target: #sdk::FromVerdictTerm<'__verdict_row>));
            quote!(#sdk::decode_binding::<#target>(row, #binding)?)
        };
        initializers.push(quote!(#field_name: #value));
    }
    let (impl_generics, _, where_clause) = generics.split_for_impl();
    let (_, ty_generics, _) = input.generics.split_for_impl();
    Ok(quote! {
        impl #impl_generics #sdk::FromVerdictRow<'__verdict_row> for #name #ty_generics #where_clause {
            fn from_verdict_row(
                row: &'__verdict_row #sdk::BindingRow,
                _: &[::std::string::String],
            ) -> ::core::result::Result<Self, #sdk::RowError> {
                ::core::result::Result::Ok(Self { #(#initializers),* })
            }
        }
    })
}

fn entity_attribute(input: &DeriveInput) -> syn::Result<LitStr> {
    let mut entity = None;
    for attribute in input.attrs.iter().filter(|a| a.path().is_ident("verdict")) {
        attribute.parse_nested_meta(|meta| {
            if !meta.path.is_ident("entity") || entity.is_some() {
                return Err(meta.error("Expected a single entity attribute"));
            }
            entity = Some(meta.value()?.parse::<LitStr>()?);
            Ok(())
        })?;
    }
    let entity = entity
        .ok_or_else(|| Error::new_spanned(&input.ident, "Missing #[verdict(entity = \"User\")]"))?;
    let name = entity.value();
    if !name.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
        || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || ["int", "integer", "number", "string", "boolean", "bool"]
            .iter()
            .any(|reserved| name.eq_ignore_ascii_case(reserved))
    {
        return Err(Error::new_spanned(
            entity,
            "Expected a non-reserved Verdict identity type",
        ));
    }
    Ok(entity)
}

fn final_type(ty: &Type, name: &str) -> bool {
    matches!(ty, Type::Path(path) if path.path.segments.last().is_some_and(|segment| segment.ident == name))
}

fn sdk_path() -> syn::Result<Tokens> {
    match crate_name("useverdict") {
        Ok(FoundCrate::Itself) => Ok(quote!(::useverdict)),
        Ok(FoundCrate::Name(name)) => {
            let name = syn::Ident::new(&name, Span::call_site());
            Ok(quote!(::#name))
        }
        Err(error) => Err(Error::new(Span::call_site(), error.to_string())),
    }
}
