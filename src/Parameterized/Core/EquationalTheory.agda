module Parameterized.Core.EquationalTheory where

open import Level using (suc; zero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Sum using (inj₁; inj₂)

open import Data.String using (String)
open import Data.Unit   using (⊤; tt)
open import Parameterized.Effects.State
open import Parameterized.Effects.File


open import Parameterized.Core.IndexedFree
open import Parameterized.Core.Lawful
open import Parameterized.Effects.Exception
open import Parameterized.Combined.Algebra

open Functor ⦃...⦄

-- Teori over Σ: hvilke ligninger (med vilkårligt Γ, A, i, j) er aksiomer
Theory : ∀ {I : Set} → ((I → I → Set₁) → (I → I → Set₁)) → Set₂
Theory {I} Σ = ∀ {i j : I} {Γ A : Set₁} → Equation Σ Γ A i j → Set₁

-- (C, alg) er en model af T
Models : ∀ {I : Set} {Σ : (I → I → Set₁) → (I → I → Set₁)} ⦃ _ : Functor Σ ⦄
           (T : Theory Σ) {C : I → I → Set₁}
       → (∀ {a j} → Σ C a j → C a j) → Set₂
Models {I} {Σ} T {C} alg =
  ∀ {i j : I} {Γ A : Set₁} (e : Equation Σ Γ A i j) → T e → respects alg e

module EquivalentComputations
         {I : Set} {Σ : (I → I → Set₁) → (I → I → Set₁)}
         ⦃ _ : Functor Σ ⦄ (T : Theory Σ) where

  infix 4 _~_

  data _~_ : ∀ {A : Set₁} {i j : I} → Free Σ A i j → Free Σ A i j → Set₂ where
    ~refl  : ∀ {A i j} {c : Free Σ A i j} → c ~ c
    ~sym   : ∀ {A i j} {c d : Free Σ A i j} → c ~ d → d ~ c
    ~trans : ∀ {A i j} {c d e : Free Σ A i j} → c ~ d → d ~ e → c ~ e
    ~cong  : ∀ {B A : Set₁} {i j l} {m m' : Free Σ B i j}
              {k k' : B → Free Σ A j l}
          → m ~ m' → (∀ x → k x ~ k' x)
          → (m >>= k) ~ (m' >>= k')
    ~eq    : ∀ {Γ B : Set₁} {i j} {e : Equation Σ Γ B i j}
          → T e → (g : Γ) → lhs e g ~ rhs e g

------------------------------------------------------------------------


