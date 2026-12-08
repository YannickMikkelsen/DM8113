module Parameterized.Combined.StateLaws (I : Set) (A : Set₁) where

open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; subst)

open import Parameterized.Core.IndexedFree
open import Parameterized.Effects.State
open import Parameterized.Effects.Exception
open import Parameterized.Core.EquationalTheory
open import Parameterized.Combined.Algebra

open CombinedAlgebra I A

module StateLaws {a : Set} (proj : ProjL I a) (inj : InjL I a I) where
  data StateVars : Set₁ where
    unitVal : StateVars
    singleVal : a → StateVars
    pairVal : a → a → StateVars

  eqGetDiscard : (i : I) → Equation Full ⊤₁ StateVars i i
  eqGetDiscard i =
      (λ _ → op (i₂ (i₁ (get proj (λ _ → pure unitVal)))))
    ≐ (λ _ → pure unitVal)

  eqPutGet : (i : I) (s : a) → Equation Full ⊤₁ StateVars i (inj i s)
  eqPutGet i s =
      (λ _ → op (i₂ (i₁ (put  inj s
               (op (i₂ (i₁ (get proj (λ s' → pure (singleVal s'))))))))))
    ≐ (λ _ → op (i₂ (i₁ (put  inj s (pure (singleVal s))))))

  eqGetPut : (i j : I) → Equation Full (ClosedProgFromAny j) ⊥₁ i j
  eqGetPut i j =
      (λ t → op (i₂ (i₁ (get proj (λ s →
               op (i₂ (i₁ (put  inj s (t (inj i s))))))))))
    ≐ (λ t → t i)

  eqGetGet : (i : I) → Equation Full ⊤₁ StateVars i i
  eqGetGet i =
      (λ _ → op (i₂ (i₁ (get proj (λ s →
               op (i₂ (i₁ (get proj (λ s' → pure (pairVal s s'))))))))))
    ≐ (λ _ → op (i₂ (i₁ (get proj (λ s → pure (pairVal s s))))))

  eqPutPut : (i : I) (s₁ s₂ : a) → inj (inj i s₁) s₂ ≡ inj i s₂
           → Equation Full ⊤₁ StateVars i (inj (inj i s₁) s₂)
  eqPutPut i s₁ s₂ coh =
      (λ _ → op (i₂ (i₁ (put  inj s₁ (op (i₂ (i₁ (put  inj s₂ (pure unitVal)))))))))
    ≐ (λ _ → subst (Free Full StateVars i) (sym coh)
               (op (i₂ (i₁ (put  inj s₂ (pure unitVal))))))

  eqGetDiscard-ok : ∀ i
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqGetDiscard i)
  eqGetDiscard-ok i gen _ = refl

  eqPutGet-ok : ∀ i s
    → proj (inj i s) ≡ s
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqPutGet i s)
  eqPutGet-ok i s coh gen _ =
    funext (λ hd → cong (λ x → gen (singleVal x) hd) coh)

  eqGetPut-ok : ∀ i j
    → inj i (proj i) ≡ i
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqGetPut i j)
  eqGetPut-ok i j coh gen t =
    funext (λ hd → cong (λ n → foldWithGen gen (t n) hd) coh)

  eqGetGet-ok : ∀ i
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqGetGet i)
  eqGetGet-ok i gen _ = refl

  eqPutPut-ok : ∀ i s₁ s₂ (coh : inj (inj i s₁) s₂ ≡ inj i s₂)
      → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqPutPut i s₁ s₂ coh)
  eqPutPut-ok i s₁ s₂ coh gen _ with inj (inj i s₁) s₂ | coh
  ... | .(inj i s₂) | refl = refl

record SCtx : Set₁ where
  field
    a    : Set
    proj : ProjL I a
    inj  : InjL I a I

module SL (c : SCtx) = StateLaws {SCtx.a c} (SCtx.proj c) (SCtx.inj c)

data StateAx : ∀ {i j : I} {Γ Q : Set₁} → Equation Full Γ Q i j → Set₁ where
  ax-get-discard : ∀ (c : SCtx) (i : I)
                  → StateAx (SL.eqGetDiscard c i)
  ax-put-get     : ∀ (c : SCtx) (i : I) (s : SCtx.a c)
                  → SCtx.proj c (SCtx.inj c i s) ≡ s
                  → StateAx (SL.eqPutGet c i s)
  ax-get-get    : ∀ (c : SCtx) (i : I)
                  → StateAx (SL.eqGetGet c i)
  ax-put-put       : ∀ (c : SCtx) (i : I) (s₁ s₂ : SCtx.a c)
                    (coh : SCtx.inj c (SCtx.inj c i s₁) s₂ ≡ SCtx.inj c i s₂)
                  → StateAx (SL.eqPutPut c i s₁ s₂ coh)
  ax-get-put      : ∀ (c : SCtx) (i j : I)
                  → SCtx.inj c i (SCtx.proj c i) ≡ i
                  → StateAx (SL.eqGetPut c i j)

stateModel : Models {Σ = Full} ⦃ fFull ⦄ StateAx {C = Continuation} algD
stateModel _ (ax-get-discard c i)      = SL.eqGetDiscard-ok c i
stateModel _ (ax-put-get c i s coh)    = SL.eqPutGet-ok c i s coh
stateModel _ (ax-get-get c i)         = SL.eqGetGet-ok c i
stateModel _ (ax-put-put c i s₁ s₂ coh) = SL.eqPutPut-ok c i s₁ s₂ coh
stateModel _ (ax-get-put c i j coh)    = SL.eqGetPut-ok c i j coh