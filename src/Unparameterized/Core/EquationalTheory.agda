module Unparameterized.Core.EquationalTheory where

open import Level using (suc; zero; Lift; lower)
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import Unparameterized.Core.Free
open Functor ⦃...⦄


liftΓ : {Σ : Set₁ → Set₁} {Γ : Set} {V : Set₁}
      → Equation Σ Γ V → Equation Σ (Lift (suc zero) Γ) V
liftΓ (l ≐ r) = (λ g → l (lower g)) ≐ (λ g → r (lower g))

-- Teori over Σ: hvilke ligninger (med vilkårligt Γ, V) er aksiomer
Theory : (Σ : Set₁ → Set₁) → Set₃
Theory Σ = ∀ {Γ V : Set₁} → Equation Σ Γ V → Set₂

-- alg er en model af T, hvis den respekterer alle aksiomer
Models : {Σ : Set₁ → Set₁} ⦃ _ : Functor Σ ⦄ (T : Theory Σ) {C : Set₁}
       → (Σ C → C) → Set₂
Models {Σ} T {C} alg = ∀ {Γ V : Set₁} (e : Equation Σ Γ V) → T e → respects alg e

module EquivalentComputations
         {Σ : Set₁ → Set₁} ⦃ _ : Functor Σ ⦄ (T : Theory Σ) where

  infix 4 _~_

  data _~_ : ∀ {A : Set₁} → Free Σ A → Free Σ A → Set₂ where
    ~refl  : ∀ {A} {c : Free Σ A} → c ~ c
    ~sym   : ∀ {A} {c d : Free Σ A} → c ~ d → d ~ c
    ~trans : ∀ {A} {c d e : Free Σ A} → c ~ d → d ~ e → c ~ e
    ~cong  : ∀ {B A : Set₁} {m m' : Free Σ B} {k k' : B → Free Σ A}
           → m ~ m' → (∀ x → k x ~ k' x)
           → (m >>= k) ~ (m' >>= k')
    ~eq    : ∀ {Γ B : Set₁} {e : Equation Σ Γ B}
           → T e → (g : Γ) → lhs e g ~ rhs e g
