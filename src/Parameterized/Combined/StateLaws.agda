module Parameterized.Combined.StateLaws (I : Set) (A : Set₁) where

open import Data.Unit          using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; subst)

open import Parameterized.Core.IndexedFree
open import Parameterized.Effects.State
open import Parameterized.Effects.Exception
open import Parameterized.Core.EquationalTheory
open import Parameterized.Combined.Algebra

open Parameterized.Combined.Algebra.FileAlg I A

module StateLaws {a : Set} (proj : ProjL I a) (inj : InjL I a I) where
  data SV : Set₁ where
    tv  : SV
    kv  : a → SV
    kv2 : a → a → SV

  eqLookDiscard : (i : I) → Equation Full ⊤₁ SV i i
  eqLookDiscard i =
      (λ _ → op (i₂ (i₁ (look proj (λ _ → pure tv)))))
    ≐ (λ _ → pure tv)

  eqSetLook : (i : I) (s : a) → Equation Full ⊤₁ SV i (inj i s)
  eqSetLook i s =
      (λ _ → op (i₂ (i₁ (set inj s
               (op (i₂ (i₁ (look proj (λ s' → pure (kv s'))))))))))
    ≐ (λ _ → op (i₂ (i₁ (set inj s (pure (kv s))))))

  eqLookSet : (i j : I) → Equation Full (ClosedProgFromAny j) ⊥₁ i j
  eqLookSet i j =
      (λ t → op (i₂ (i₁ (look proj (λ s →
               op (i₂ (i₁ (set inj s (t (inj i s))))))))))
    ≐ (λ t → t i)

  eqLookLook : (i : I) → Equation Full ⊤₁ SV i i
  eqLookLook i =
      (λ _ → op (i₂ (i₁ (look proj (λ s →
               op (i₂ (i₁ (look proj (λ s' → pure (kv2 s s'))))))))))
    ≐ (λ _ → op (i₂ (i₁ (look proj (λ s → pure (kv2 s s))))))

  eqSetSet : (i : I) (s₁ s₂ : a) → inj (inj i s₁) s₂ ≡ inj i s₂
           → Equation Full ⊤₁ SV i (inj (inj i s₁) s₂)
  eqSetSet i s₁ s₂ coh =
      (λ _ → op (i₂ (i₁ (set inj s₁ (op (i₂ (i₁ (set inj s₂ (pure tv)))))))))
    ≐ (λ _ → subst (Free Full SV i) (sym coh)
               (op (i₂ (i₁ (set inj s₂ (pure tv))))))

  eqLookDiscard-ok : ∀ i
    → respects {Σ = Full} {C = C} ⦃ fFull ⦄ algD (eqLookDiscard i)
  eqLookDiscard-ok i gen _ = refl

  eqSetLook-ok : ∀ i s
    → proj (inj i s) ≡ s
    → respects {Σ = Full} {C = C} ⦃ fFull ⦄ algD (eqSetLook i s)
  eqSetLook-ok i s coh gen _ =
    funext (λ hd → cong (λ x → gen (kv x) hd) coh)

  eqLookSet-ok : ∀ i j
    → inj i (proj i) ≡ i
    → respects {Σ = Full} {C = C} ⦃ fFull ⦄ algD (eqLookSet i j)
  eqLookSet-ok i j coh gen t =
    funext (λ hd → cong (λ n → foldWithGen gen (t n) hd) coh)

  eqLookLook-ok : ∀ i
    → respects {Σ = Full} {C = C} ⦃ fFull ⦄ algD (eqLookLook i)
  eqLookLook-ok i gen _ = refl

  eqSetSet-ok : ∀ i s₁ s₂ (coh : inj (inj i s₁) s₂ ≡ inj i s₂)
      → respects {Σ = Full} {C = C} ⦃ fFull ⦄ algD (eqSetSet i s₁ s₂ coh)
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
                  → StateAx (SL.eqLookDiscard Continuation i)
  ax-set-look     : ∀ (c : SCtx) (i : I) (s : SCtx.a c)
                  → SCtx.proj Continuation (SCtx.inj Continuation i s) ≡ s
                  → StateAx (SL.eqSetLook Continuation i s)
  ax-look-look    : ∀ (c : SCtx) (i : I)
                  → StateAx (SL.eqLookLook Continuation i)
  ax-set-set      : ∀ (c : SCtx) (i : I) (s₁ s₂ : SCtx.a c)
                    (coh : SCtx.inj Continuation (SCtx.inj Continuation i s₁) s₂ ≡ SCtx.inj Continuation i s₂)
                  → StateAx (SL.eqSetSet Continuation i s₁ s₂ coh)
  ax-look-set     : ∀ (c : SCtx) (i j : I)
                  → SCtx.inj Continuation i (SCtx.proj Continuation i) ≡ i
                  → StateAx (SL.eqLookSet Continuation i j)

stateModel : Models {Σ = Full} ⦃ fFull ⦄ StateAx {C = C} algD
stateModel _ (ax-look-discard Continuation i)      = SL.eqLookDiscard-ok Continuation i
stateModel _ (ax-set-look Continuation i s coh)    = SL.eqSetLook-ok Continuation i s coh
stateModel _ (ax-look-look Continuation i)         = SL.eqLookLook-ok Continuation i
stateModel _ (ax-set-set Continuation i s₁ s₂ coh) = SL.eqSetSet-ok Continuation i s₁ s₂ coh
stateModel _ (ax-look-set Continuation i j coh)    = SL.eqLookSet-ok Continuation i j coh