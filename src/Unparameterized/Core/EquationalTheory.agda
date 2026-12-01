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
       → (Σ Continuation → C) → Set₂
Models {Σ} T {C} alg = ∀ {Γ V : Set₁} (e : Equation Σ Γ V) → T e → respects alg e

module EquivalentComputations
         {Σ : Set₁ → Set₁} ⦃ _ : Functor Σ ⦄ (T : Theory Σ) where

  infix 4 _~_

  data _~_ : ∀ {A : Set₁} → Free Σ A → Free Σ A → Set₂ where
    ~refl  : ∀ {A} {c : Free Σ A} → Continuation ~ c
    ~sym   : ∀ {A} {c d : Free Σ A} → Continuation ~ d → d ~ c
    ~trans : ∀ {A} {c d e : Free Σ A} → Continuation ~ d → d ~ e → Continuation ~ e

    -- C: kongruens med bind
    ~cong  : ∀ {B A : Set₁} {m m' : Free Σ B} {k k' : B → Free Σ A}
           → m ~ m' → (∀ x → k x ~ k' x)
           → (m >>= k) ~ (m' >>= k')

    -- Eq: ingen k
    ~eq    : ∀ {Γ B : Set₁} {e : Equation Σ Γ B}
           → T e → (g : Γ) → lhs e g ~ rhs e g

_∪_ : {Σ : Set₁ → Set₁} → Theory Σ → Theory Σ → Theory Σ
(T₁ ∪ T₂) e = T₁ e ⊎ T₂ e

∪-model : {Σ : Set₁ → Set₁} ⦃ _ : Functor Σ ⦄ (T₁ T₂ : Theory Σ) {C : Set₁}
          {alg : Σ Continuation → C}
        → Models T₁ alg → Models T₂ alg → Models (T₁ ∪ T₂) alg
∪-model T₁ T₂ m₁ m₂ e (inj₁ t) = m₁ e t
∪-model T₁ T₂ m₁ m₂ e (inj₂ t) = m₂ e t

_⊗⟨_⟩_ : {Σ : Set₁ → Set₁} → Theory Σ → Theory Σ → Theory Σ → Theory Σ
T₁ ⊗⟨ Comm ⟩ T₂ = (T₁ ∪ T₂) ∪ Comm

⊗-model : {Σ : Set₁ → Set₁} ⦃ _ : Functor Σ ⦄ (T₁ T₂ Comm : Theory Σ) {C : Set₁}
          {alg : Σ Continuation → C}
        → Models T₁ alg → Models T₂ alg → Models Comm alg
        → Models (T₁ ⊗⟨ Comm ⟩ T₂) alg
⊗-model T₁ T₂ Comm m₁ m₂ mc =
  ∪-model (T₁ ∪ T₂) Comm (∪-model T₁ T₂ m₁ m₂) mc