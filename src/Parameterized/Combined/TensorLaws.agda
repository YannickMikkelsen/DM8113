module Parameterized.Combined.TensorLaws (I : Set) (A : Set₁) where

open import Data.Unit          using (⊤; tt)
open import Data.String        using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)

open import Parameterized.Core.IndexedFree
open import Parameterized.Effects.State
open import Parameterized.Effects.File
open import Parameterized.Effects.Exception
open import Parameterized.Core.EquationalTheory
open import Parameterized.Combined.Algebra
open Parameterized.Combined.Algebra.FileAlg I A

module TensorLaws {a : Set} (proj : ProjL I a) (inj : InjL I a I)
                  (getOC : ProjF I) (injₒ : InjF I Open I) (injc : InjF I Closed I)
                  (pi : ProjInjIndep getOC inj) (ic : InjInjComm injₒ inj) (ic′ : InjInjComm injc inj)
                  (pio : ProjInjIndep proj injₒ) (pic : ProjInjIndep proj injc) where

  open ProjInjIndep pi
  open InjInjComm ic

  data TV : Set₁ where
    ka : a → TV
    kb : a → String → TV
    kr : String → TV
    ku : TV

  eqGetFopen : (i : I) (p : getOC i ≡ Closed) (f : String)
             → Equation Full ⊤₁ TV i (injₒ i SOpen)
  eqGetFopen i p f =
      (λ _ → op (i₂ (i₁ (look proj (λ s →
               op (i₂ (i₂ (fopen getOC p injₒ f (pure (ka s))))))))))
    ≐ (λ _ → op (i₂ (i₂ (fopen getOC p injₒ f
               (op (i₂ (i₁ (look proj (λ s → pure (ka s))))))))))

  eqGetFread : (i : I) (p : getOC i ≡ Open) → Equation Full ⊤₁ TV i i
  eqGetFread i p =
      (λ _ → op (i₂ (i₁ (look proj (λ s →
               op (i₂ (i₂ (fread getOC p (λ r → pure (kb s r))))))))))
    ≐ (λ _ → op (i₂ (i₂ (fread getOC p (λ r →
               op (i₂ (i₁ (look proj (λ s → pure (kb s r))))))))))

  eqGetFwrite : (i : I) (p : getOC i ≡ Open) (t : String) → Equation Full ⊤₁ TV i i
  eqGetFwrite i p t =
      (λ _ → op (i₂ (i₁ (look proj (λ s →
               op (i₂ (i₂ (fwrite getOC p t (pure (ka s))))))))))
    ≐ (λ _ → op (i₂ (i₂ (fwrite getOC p t
               (op (i₂ (i₁ (look proj (λ s → pure (ka s))))))))))

  eqGetFclose : (i : I) (p : getOC i ≡ Open)
              → Equation Full ⊤₁ TV i (injc i SClosed)
  eqGetFclose i p =
      (λ _ → op (i₂ (i₁ (look proj (λ s →
               op (i₂ (i₂ (fclose getOC p injc (pure (ka s))))))))))
    ≐ (λ _ → op (i₂ (i₂ (fclose getOC p injc
               (op (i₂ (i₁ (look proj (λ s → pure (ka s))))))))))

  eqPutFopen : (i : I) (v : a) (p : getOC i ≡ Closed) (f : String)
             → Equation Full ⊤₁ TV i (injₒ (inj i v) SOpen)
  eqPutFopen i v p f =
      (λ _ → op (i₂ (i₁ (set inj v
               (op (i₂ (i₂ (fopen getOC (trans (proj-inj i v) p) injₒ f
                                  (pure ku)))))))))
    ≐ (λ _ → subst (Free Full TV i) (sym (inj-comm i SOpen v))
               (op (i₂ (i₂ (fopen getOC p injₒ f
                 (op (i₂ (i₁ (set inj v (pure ku))))))))))

  eqPutFread : (i : I) (v : a) (p : getOC i ≡ Open)
             → Equation Full ⊤₁ TV i (inj i v)
  eqPutFread i v p =
      (λ _ → op (i₂ (i₁ (set inj v
               (op (i₂ (i₂ (fread getOC (trans (proj-inj i v) p)
                                  (λ r → pure (kr r))))))))))
    ≐ (λ _ → op (i₂ (i₂ (fread getOC p (λ r →
               op (i₂ (i₁ (set inj v (pure (kr r))))))))))

  eqPutFwrite : (i : I) (v : a) (p : getOC i ≡ Open) (t : String)
              → Equation Full ⊤₁ TV i (inj i v)
  eqPutFwrite i v p t =
      (λ _ → op (i₂ (i₁ (set inj v
               (op (i₂ (i₂ (fwrite getOC (trans (proj-inj i v) p) t (pure ku)))))))))
    ≐ (λ _ → op (i₂ (i₂ (fwrite getOC p t
               (op (i₂ (i₁ (set inj v (pure ku)))))))))

  eqPutFclose : (i : I) (v : a) (p : getOC i ≡ Open)
              → Equation Full ⊤₁ TV i (injc (inj i v) SClosed)
  eqPutFclose i v p =
      (λ _ → op (i₂ (i₁ (set inj v
               (op (i₂ (i₂ (fclose getOC (trans (proj-inj i v) p) injc
                                   (pure ku)))))))))
    ≐ (λ _ → subst (Free Full TV i) (sym (InjInjComm.inj-comm ic′ i SClosed v))
               (op (i₂ (i₂ (fclose getOC p injc
                 (op (i₂ (i₁ (set inj v (pure ku))))))))))

  eqGetFopen-ok : ∀ i p f
    → respects {Σ = Full} {C = C} ⦃ fFull ⦄ algD (eqGetFopen i p f)
  eqGetFopen-ok i p f gen _ =
    funext (λ hd → cong (λ s → gen (ka s) hd) (sym (ProjInjIndep.proj-inj pio i SOpen)))

  eqGetFread-ok : ∀ i p
    → respects {Σ = Full} {C = C} ⦃ fFull ⦄ algD (eqGetFread i p)
  eqGetFread-ok i p gen _ = refl

  eqGetFwrite-ok : ∀ i p t′
    → respects {Σ = Full} {C = C} ⦃ fFull ⦄ algD (eqGetFwrite i p t′)
  eqGetFwrite-ok i p t′ gen _ = refl

  eqGetFclose-ok : ∀ i p
    → respects {Σ = Full} {C = C} ⦃ fFull ⦄ algD (eqGetFclose i p)
  eqGetFclose-ok i p gen _ =
    funext (λ hd → cong (λ s → gen (ka s) hd) (sym (ProjInjIndep.proj-inj pic i SClosed)))

  eqPutFopen-ok : ∀ i v p f
    → respects {Σ = Full} {C = C} ⦃ fFull ⦄ algD (eqPutFopen i v p f)
  eqPutFopen-ok i v p f gen _
    with injₒ (inj i v) SOpen | inj-comm i SOpen v
  ... | .(inj (injₒ i SOpen) v) | refl = refl

  eqPutFread-ok : ∀ i v p
    → respects {Σ = Full} {C = C} ⦃ fFull ⦄ algD (eqPutFread i v p)
  eqPutFread-ok i v p gen _ = refl

  eqPutFwrite-ok : ∀ i v p t′
    → respects {Σ = Full} {C = C} ⦃ fFull ⦄ algD (eqPutFwrite i v p t′)
  eqPutFwrite-ok i v p t′ gen _ = refl

  eqPutFclose-ok : ∀ i v p
    → respects {Σ = Full} {C = C} ⦃ fFull ⦄ algD (eqPutFclose i v p)
  eqPutFclose-ok i v p gen _
    with injc (inj i v) SClosed | InjInjComm.inj-comm ic′ i SClosed v
  ... | .(inj (injc i SClosed) v) | refl = refl

record TCtx : Set₁ where
  field
    a     : Set
    proj  : ProjL I a
    inj   : InjL I a I
    getOC : ProjF I
    injₒ  : InjF I Open I
    injc  : InjF I Closed I
    pi    : ProjInjIndep getOC inj
    ic    : InjInjComm injₒ inj
    ic′   : InjInjComm injc inj
    pio   : ProjInjIndep proj injₒ
    pic   : ProjInjIndep proj injc

module TL (c : TCtx) =
  TensorLaws {TCtx.a c} (TCtx.proj c) (TCtx.inj c) (TCtx.getOC c)
             (TCtx.injₒ c) (TCtx.injc c) (TCtx.pi c) (TCtx.ic c) (TCtx.ic′ c)
             (TCtx.pio c) (TCtx.pic c)

data CommSF : ∀ {i j : I} {Γ Q : Set₁} → Equation Full Γ Q i j → Set₁ where
  ax-get-fopen  : ∀ (c : TCtx) (i : I) (p : TCtx.getOC Continuation i ≡ Closed) (f : String)
                → CommSF (TL.eqGetFopen Continuation i p f)
  ax-get-fread  : ∀ (c : TCtx) (i : I) (p : TCtx.getOC Continuation i ≡ Open)
                → CommSF (TL.eqGetFread Continuation i p)
  ax-get-fwrite : ∀ (c : TCtx) (i : I) (p : TCtx.getOC Continuation i ≡ Open) (t : String)
                → CommSF (TL.eqGetFwrite Continuation i p t)
  ax-get-fclose : ∀ (c : TCtx) (i : I) (p : TCtx.getOC Continuation i ≡ Open)
                → CommSF (TL.eqGetFclose Continuation i p)
  ax-put-fopen  : ∀ (c : TCtx) (i : I) (v : TCtx.a c)
                    (p : TCtx.getOC Continuation i ≡ Closed) (f : String)
                → CommSF (TL.eqPutFopen Continuation i v p f)
  ax-put-fread  : ∀ (c : TCtx) (i : I) (v : TCtx.a c) (p : TCtx.getOC Continuation i ≡ Open)
                → CommSF (TL.eqPutFread Continuation i v p)
  ax-put-fwrite : ∀ (c : TCtx) (i : I) (v : TCtx.a c) (p : TCtx.getOC Continuation i ≡ Open)
                    (t : String)
                → CommSF (TL.eqPutFwrite Continuation i v p t)
  ax-put-fclose : ∀ (c : TCtx) (i : I) (v : TCtx.a c) (p : TCtx.getOC Continuation i ≡ Open)
                → CommSF (TL.eqPutFclose Continuation i v p)

commSFModel : Models {Σ = Full} ⦃ fFull ⦄ CommSF {C = C} algD
commSFModel _ (ax-get-fopen Continuation i p f)    = TL.eqGetFopen-ok Continuation i p f
commSFModel _ (ax-get-fread Continuation i p)      = TL.eqGetFread-ok Continuation i p
commSFModel _ (ax-get-fwrite Continuation i p t)   = TL.eqGetFwrite-ok Continuation i p t
commSFModel _ (ax-get-fclose Continuation i p)     = TL.eqGetFclose-ok Continuation i p
commSFModel _ (ax-put-fopen Continuation i v p f)  = TL.eqPutFopen-ok Continuation i v p f
commSFModel _ (ax-put-fread Continuation i v p)    = TL.eqPutFread-ok Continuation i v p
commSFModel _ (ax-put-fwrite Continuation i v p t) = TL.eqPutFwrite-ok Continuation i v p t
commSFModel _ (ax-put-fclose Continuation i v p)   = TL.eqPutFclose-ok Continuation i v p