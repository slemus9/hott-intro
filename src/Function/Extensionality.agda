open import Type using (Type)
open import Identity.Base using (_≡_; refl; refl-of; adp)
open import Empty
open import Empty.Negation

module Function.Extensionality where

{-
  TODO: Is there a better representation?
-}
postulate
  ∀-extensionality : {A : Type} {B : A -> Type} {f g : (x : A) -> B x}
    -> (∀ x -> f x ≡ g x)
    -> f ≡ g

not-∀-extensionality : {A : Type} {B : A -> Type} {f g : (x : A) -> B x}
  -> ¬ (∀ x -> f x ≡ g x)
  -> ¬ (f ≡ g)
not-∀-extensionality {A} {B} {f} {.f} not-all refl = 
  ex-falso (not-all λ x -> adp f (refl-of x))

extensionality : {A B : Type} {f g : A -> B}
    -> (∀ x -> f x ≡ g x)
    -> f ≡ g
extensionality {A} {B} = ∀-extensionality {A} {λ _ -> B}
