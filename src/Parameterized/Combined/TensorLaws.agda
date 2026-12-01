module Parameterized.Combined.TensorLaws (I : Set) (A : Set₁) where

open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)

open import Parameterized.Core.IndexedFree
open import Parameterized.Effects.State
open import Parameterized.Effects.File
open import Parameterized.Effects.Exception
open import Parameterized.Core.EquationalTheory
open import Parameterized.Combined.Algebra

open CombinedAlgebra I A

module TensorLaws {stateType : Set}
                  (projState : ProjL I stateType) (injState : InjL I stateType I)
                  (getFileStatus : ProjF I) (injOpen : InjF I Open I) (injClosed : InjF I Closed I)
                  (statusIndepOfSet : ProjInjIndep getFileStatus injState)
                  (commOpenSet : InjInjComm injOpen injState)
                  (commClosedSet : InjInjComm injClosed injState)
                  (stateIndepOfOpen : ProjInjIndep projState injOpen)
                  (stateIndepOfClosed : ProjInjIndep projState injClosed) where

  open ProjInjIndep statusIndepOfSet
  open InjInjComm commOpenSet

  data TensorVars : Set₁ where
    stateOnly : stateType → TensorVars
    stateAndContent : stateType → String → TensorVars
    fileContent : String → TensorVars
    unitResult : TensorVars

  eqGetFopen : (i : I) (p : getFileStatus i ≡ Closed) (f : String)
             → Equation Full ⊤₁ TensorVars i (injOpen i SOpen)
  eqGetFopen i p f =
      (λ _ → op (i₂ (i₁ (look projState (λ s →
               op (i₂ (i₂ (fopen getFileStatus p injOpen f (pure (stateOnly s))))))))))
    ≐ (λ _ → op (i₂ (i₂ (fopen getFileStatus p injOpen f
               (op (i₂ (i₁ (look projState (λ s → pure (stateOnly s))))))))))

  eqGetFread : (i : I) (p : getFileStatus i ≡ Open) → Equation Full ⊤₁ TensorVars i i
  eqGetFread i p =
      (λ _ → op (i₂ (i₁ (look projState (λ s →
               op (i₂ (i₂ (fread getFileStatus p (λ r → pure (stateAndContent s r))))))))))
    ≐ (λ _ → op (i₂ (i₂ (fread getFileStatus p (λ r →
               op (i₂ (i₁ (look projState (λ s → pure (stateAndContent s r))))))))))

  eqGetFwrite : (i : I) (p : getFileStatus i ≡ Open) (t : String) → Equation Full ⊤₁ TensorVars i i
  eqGetFwrite i p t =
      (λ _ → op (i₂ (i₁ (look projState (λ s →
               op (i₂ (i₂ (fwrite getFileStatus p t (pure (stateOnly s))))))))))
    ≐ (λ _ → op (i₂ (i₂ (fwrite getFileStatus p t
               (op (i₂ (i₁ (look projState (λ s → pure (stateOnly s))))))))))

  eqGetFclose : (i : I) (p : getFileStatus i ≡ Open)
              → Equation Full ⊤₁ TensorVars i (injClosed i SClosed)
  eqGetFclose i p =
      (λ _ → op (i₂ (i₁ (look projState (λ s →
               op (i₂ (i₂ (fclose getFileStatus p injClosed (pure (stateOnly s))))))))))
    ≐ (λ _ → op (i₂ (i₂ (fclose getFileStatus p injClosed
               (op (i₂ (i₁ (look projState (λ s → pure (stateOnly s))))))))))

  eqPutFopen : (i : I) (v : stateType) (p : getFileStatus i ≡ Closed) (f : String)
             → Equation Full ⊤₁ TensorVars i (injOpen (injState i v) SOpen)
  eqPutFopen i v p f =
      (λ _ → op (i₂ (i₁ (set injState v
               (op (i₂ (i₂ (fopen getFileStatus (trans (proj-inj i v) p) injOpen f
                                  (pure unitResult)))))))))
    ≐ (λ _ → subst (Free Full TensorVars i) (sym (inj-comm i SOpen v))
               (op (i₂ (i₂ (fopen getFileStatus p injOpen f
                 (op (i₂ (i₁ (set injState v (pure unitResult))))))))))

  eqPutFread : (i : I) (v : stateType) (p : getFileStatus i ≡ Open)
             → Equation Full ⊤₁ TensorVars i (injState i v)
  eqPutFread i v p =
      (λ _ → op (i₂ (i₁ (set injState v
               (op (i₂ (i₂ (fread getFileStatus (trans (proj-inj i v) p)
                                  (λ r → pure (fileContent r))))))))))
    ≐ (λ _ → op (i₂ (i₂ (fread getFileStatus p (λ r →
               op (i₂ (i₁ (set injState v (pure (fileContent r))))))))))

  eqPutFwrite : (i : I) (v : stateType) (p : getFileStatus i ≡ Open) (t : String)
              → Equation Full ⊤₁ TensorVars i (injState i v)
  eqPutFwrite i v p t =
      (λ _ → op (i₂ (i₁ (set injState v
               (op (i₂ (i₂ (fwrite getFileStatus (trans (proj-inj i v) p) t (pure unitResult)))))))))
    ≐ (λ _ → op (i₂ (i₂ (fwrite getFileStatus p t
               (op (i₂ (i₁ (set injState v (pure unitResult)))))))))

  eqPutFclose : (i : I) (v : stateType) (p : getFileStatus i ≡ Open)
              → Equation Full ⊤₁ TensorVars i (injClosed (injState i v) SClosed)
  eqPutFclose i v p =
      (λ _ → op (i₂ (i₁ (set injState v
               (op (i₂ (i₂ (fclose getFileStatus (trans (proj-inj i v) p) injClosed
                                   (pure unitResult)))))))))
    ≐ (λ _ → subst (Free Full TensorVars i) (sym (InjInjComm.inj-comm commClosedSet i SClosed v))
               (op (i₂ (i₂ (fclose getFileStatus p injClosed
                 (op (i₂ (i₁ (set injState v (pure unitResult))))))))))

  eqGetFopen-ok : ∀ i p f
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqGetFopen i p f)
  eqGetFopen-ok i p f gen _ =
    funext (λ hd → cong (λ s → gen (stateOnly s) hd) (sym (ProjInjIndep.proj-inj stateIndepOfOpen i SOpen)))

  eqGetFread-ok : ∀ i p
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqGetFread i p)
  eqGetFread-ok i p gen _ = refl

  eqGetFwrite-ok : ∀ i p t′
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqGetFwrite i p t′)
  eqGetFwrite-ok i p t′ gen _ = refl

  eqGetFclose-ok : ∀ i p
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqGetFclose i p)
  eqGetFclose-ok i p gen _ =
    funext (λ hd → cong (λ s → gen (stateOnly s) hd) (sym (ProjInjIndep.proj-inj stateIndepOfClosed i SClosed)))

  eqPutFopen-ok : ∀ i v p f
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqPutFopen i v p f)
  eqPutFopen-ok i v p f gen _
    with injOpen (injState i v) SOpen | inj-comm i SOpen v
  ... | .(injState (injOpen i SOpen) v) | refl = refl

  eqPutFread-ok : ∀ i v p
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqPutFread i v p)
  eqPutFread-ok i v p gen _ = refl

  eqPutFwrite-ok : ∀ i v p t′
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqPutFwrite i v p t′)
  eqPutFwrite-ok i v p t′ gen _ = refl

  eqPutFclose-ok : ∀ i v p
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqPutFclose i v p)
  eqPutFclose-ok i v p gen _
    with injClosed (injState i v) SClosed | InjInjComm.inj-comm commClosedSet i SClosed v
  ... | .(injState (injClosed i SClosed) v) | refl = refl

record TCtx : Set₁ where
  field
    stateType          : Set
    projState          : ProjL I stateType
    injState           : InjL I stateType I
    getFileStatus      : ProjF I
    injOpen            : InjF I Open I
    injClosed          : InjF I Closed I
    statusIndepOfSet   : ProjInjIndep getFileStatus injState
    commOpenSet        : InjInjComm injOpen injState
    commClosedSet      : InjInjComm injClosed injState
    stateIndepOfOpen   : ProjInjIndep projState injOpen
    stateIndepOfClosed : ProjInjIndep projState injClosed

module TL (c : TCtx) =
  TensorLaws {TCtx.stateType c} (TCtx.projState c) (TCtx.injState c)
             (TCtx.getFileStatus c) (TCtx.injOpen c) (TCtx.injClosed c)
             (TCtx.statusIndepOfSet c) (TCtx.commOpenSet c) (TCtx.commClosedSet c)
             (TCtx.stateIndepOfOpen c) (TCtx.stateIndepOfClosed c)

data CommSF : ∀ {i j : I} {Γ Q : Set₁} → Equation Full Γ Q i j → Set₁ where
  ax-get-fopen  : ∀ (c : TCtx) (i : I) (p : TCtx.getFileStatus c i ≡ Closed) (f : String)
                → CommSF (TL.eqGetFopen c i p f)
  ax-get-fread  : ∀ (c : TCtx) (i : I) (p : TCtx.getFileStatus c i ≡ Open)
                → CommSF (TL.eqGetFread c i p)
  ax-get-fwrite : ∀ (c : TCtx) (i : I) (p : TCtx.getFileStatus c i ≡ Open) (t : String)
                → CommSF (TL.eqGetFwrite c i p t)
  ax-get-fclose : ∀ (c : TCtx) (i : I) (p : TCtx.getFileStatus c i ≡ Open)
                → CommSF (TL.eqGetFclose c i p)
  ax-put-fopen  : ∀ (c : TCtx) (i : I) (v : TCtx.stateType c)
                    (p : TCtx.getFileStatus c i ≡ Closed) (f : String)
                → CommSF (TL.eqPutFopen c i v p f)
  ax-put-fread  : ∀ (c : TCtx) (i : I) (v : TCtx.stateType c) (p : TCtx.getFileStatus c i ≡ Open)
                → CommSF (TL.eqPutFread c i v p)
  ax-put-fwrite : ∀ (c : TCtx) (i : I) (v : TCtx.stateType c) (p : TCtx.getFileStatus c i ≡ Open)
                    (t : String)
                → CommSF (TL.eqPutFwrite c i v p t)
  ax-put-fclose : ∀ (c : TCtx) (i : I) (v : TCtx.stateType c) (p : TCtx.getFileStatus c i ≡ Open)
                → CommSF (TL.eqPutFclose c i v p)

commSFModel : Models {Σ = Full} ⦃ fFull ⦄ CommSF {C = Continuation} algD
commSFModel _ (ax-get-fopen c i p f)    = TL.eqGetFopen-ok c i p f
commSFModel _ (ax-get-fread c i p)      = TL.eqGetFread-ok c i p
commSFModel _ (ax-get-fwrite c i p t)   = TL.eqGetFwrite-ok c i p t
commSFModel _ (ax-get-fclose c i p)     = TL.eqGetFclose-ok c i p
commSFModel _ (ax-put-fopen c i v p f)  = TL.eqPutFopen-ok c i v p f
commSFModel _ (ax-put-fread c i v p)    = TL.eqPutFread-ok c i v p
commSFModel _ (ax-put-fwrite c i v p t) = TL.eqPutFwrite-ok c i v p t
commSFModel _ (ax-put-fclose c i v p)   = TL.eqPutFclose-ok c i v p