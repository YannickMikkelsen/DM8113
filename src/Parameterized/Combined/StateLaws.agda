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

  eqLookDiscard : (i : I) → Equation Full ⊤₁ StateVars i i
  eqLookDiscard i =
      (λ _ → op (i₂ (i₁ (look proj (λ _ → pure unitVal)))))
    ≐ (λ _ → pure unitVal)

  eqSetLook : (i : I) (s : a) → Equation Full ⊤₁ StateVars i (inj i s)
  eqSetLook i s =
      (λ _ → op (i₂ (i₁ (set inj s
               (op (i₂ (i₁ (look proj (λ s' → pure (singleVal s'))))))))))
    ≐ (λ _ → op (i₂ (i₁ (set inj s (pure (singleVal s))))))

  eqLookSet : (i j : I) → Equation Full (ClosedProgFromAny j) ⊥₁ i j
  eqLookSet i j =
      (λ t → op (i₂ (i₁ (look proj (λ s →
               op (i₂ (i₁ (set inj s (t (inj i s))))))))))
    ≐ (λ t → t i)

  eqLookLook : (i : I) → Equation Full ⊤₁ StateVars i i
  eqLookLook i =
      (λ _ → op (i₂ (i₁ (look proj (λ s →
               op (i₂ (i₁ (look proj (λ s' → pure (pairVal s s'))))))))))
    ≐ (λ _ → op (i₂ (i₁ (look proj (λ s → pure (pairVal s s))))))

  eqSetSet : (i : I) (s₁ s₂ : a) → inj (inj i s₁) s₂ ≡ inj i s₂
           → Equation Full ⊤₁ StateVars i (inj (inj i s₁) s₂)
  eqSetSet i s₁ s₂ coh =
      (λ _ → op (i₂ (i₁ (set inj s₁ (op (i₂ (i₁ (set inj s₂ (pure unitVal)))))))))
    ≐ (λ _ → subst (Free Full StateVars i) (sym coh)
               (op (i₂ (i₁ (set inj s₂ (pure unitVal))))))

  eqLookDiscard-ok : ∀ i
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqLookDiscard i)
  eqLookDiscard-ok i gen _ = refl

  eqSetLook-ok : ∀ i s
    → proj (inj i s) ≡ s
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqSetLook i s)
  eqSetLook-ok i s coh gen _ =
    funext (λ hd → cong (λ x → gen (singleVal x) hd) coh)

  eqLookSet-ok : ∀ i j
    → inj i (proj i) ≡ i
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqLookSet i j)
  eqLookSet-ok i j coh gen t =
    funext (λ hd → cong (λ n → foldWithGen gen (t n) hd) coh)

  eqLookLook-ok : ∀ i
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqLookLook i)
  eqLookLook-ok i gen _ = refl

  eqSetSet-ok : ∀ i s₁ s₂ (coh : inj (inj i s₁) s₂ ≡ inj i s₂)
      → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqSetSet i s₁ s₂ coh)
  eqSetSet-ok i s₁ s₂ coh gen _ with inj (inj i s₁) s₂ | coh
  ... | .(inj i s₂) | refl = refl

record SCtx : Set₁ where
  field
    a    : Set
    proj : ProjL I a
    inj  : InjL I a I

module SL (c : SCtx) = StateLaws {SCtx.a c} (SCtx.proj c) (SCtx.inj c)

data StateAx : ∀ {i j : I} {Γ Q : Set₁} → Equation Full Γ Q i j → Set₁ where
  ax-look-discard : ∀ (c : SCtx) (i : I)
                  → StateAx (SL.eqLookDiscard c i)
  ax-set-look     : ∀ (c : SCtx) (i : I) (s : SCtx.a c)
                  → SCtx.proj c (SCtx.inj c i s) ≡ s
                  → StateAx (SL.eqSetLook c i s)
  ax-look-look    : ∀ (c : SCtx) (i : I)
                  → StateAx (SL.eqLookLook c i)
  ax-set-set      : ∀ (c : SCtx) (i : I) (s₁ s₂ : SCtx.a c)
                    (coh : SCtx.inj c (SCtx.inj c i s₁) s₂ ≡ SCtx.inj c i s₂)
                  → StateAx (SL.eqSetSet c i s₁ s₂ coh)
  ax-look-set     : ∀ (c : SCtx) (i j : I)
                  → SCtx.inj c i (SCtx.proj c i) ≡ i
                  → StateAx (SL.eqLookSet c i j)

stateModel : Models {Σ = Full} ⦃ fFull ⦄ StateAx {C = Continuation} algD
stateModel _ (ax-look-discard c i)      = SL.eqLookDiscard-ok c i
stateModel _ (ax-set-look c i s coh)    = SL.eqSetLook-ok c i s coh
stateModel _ (ax-look-look c i)         = SL.eqLookLook-ok c i
stateModel _ (ax-set-set c i s₁ s₂ coh) = SL.eqSetSet-ok c i s₁ s₂ coh
stateModel _ (ax-look-set c i j coh)    = SL.eqLookSet-ok c i j coh