open import Type using (Type)
open import Empty.Base
open import Empty.Negation.Base
open import DependentPair.Base

module DependentPair.Quantified where

exists-not-as-not-forall : {A : Type} {B : A -> Type}
  -> Σ A (λ x -> ¬ (B x))
  -> ¬ (∀ x -> B x)
exists-not-as-not-forall (x , not-B) all-B = ex-falso (not-B (all-B x))
