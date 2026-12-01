module Unparameterized.Examples.StateFileCombined where

open import Data.Unit          using (⊤; tt)
open import Data.Maybe         using (Maybe; just; nothing)
open import Data.String        using (String)
open import Data.Product       using (_×_; _,_)
open import Data.Nat           using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Level using (suc; zero; Lift; lower; lift)
open import Data.Sum using (inj₁; inj₂)


open import Unparameterized.Core.Free
open import Unparameterized.Core.Lawful
open import Unparameterized.Effects.State
open import Unparameterized.Effects.File
open import Unparameterized.Effects.Exception
open import Unparameterized.Core.EquationalTheory

open Functor ⦃...⦄

module FileAlg (S : Set) (A : Set₁) where

  -- Signatur: state + fil, begge rene funktorer, ingen Opr
  Sg : Set₁ → Set₁
  Sg = StateOp S + FileOpS

  R : Set₁
  R = Maybe A × S

  D : Set₁
  D = S → HFile R

  αD : Sg D → D
  αD (i₁ (get k))    = λ s → k s s
  αD (i₁ (put s' k)) = λ _ → k s'
  αD (i₂ f)          = λ s → algFile (fmap (λ (k : D) → k s) f)

  lawfulSg : Lawful Sg
  lawfulSg = lawful+ lawfulState lawfulFile

  module G = Gen Sg lawfulSg D αD

  Full : Set₁ → Set₁
  Full = G.S              -- = Exc J + (StateOp S + FileOpS)

  C : Set₁
  C = G.C

  algD : Full C → C
  algD = G.algE

  ----------------------------------------------------------------------
  -- Variabeltyper

  data SVar : Set₁ where
    tv  : SVar
    kv  : S → SVar
    kv2 : S → S → SVar

  data FV : Set₁ where
    tv : FV
    kr : String → FV
    kr2 : String → String → FV

  ----------------------------------------------------------------------
  -- State-love

  eqGQ : Equation Full ⊤ SVar
  eqGQ = (λ _ → op (i₂ (i₁ (get (λ _ → pure tv))))) ≐ (λ _ → pure tv)

  eqPG : Equation Full S SVar
  eqPG = (λ s → op (i₂ (i₁ (put s (op (i₂ (i₁ (get (λ s' → pure (kv s'))))))))))
         ≐ (λ s → op (i₂ (i₁ (put s (pure (kv s))))))

  eqGP : Equation Full ⊤ SVar
  eqGP = (λ _ → op (i₂ (i₁ (get (λ s → op (i₂ (i₁ (put s (pure tv))))))))) ≐ (λ _ → pure tv)

  eqGG : Equation Full ⊤ SVar
  eqGG = (λ _ → op (i₂ (i₁ (get (λ s → op (i₂ (i₁ (get (λ s' → pure (kv2 s s')))))))))) 
         ≐ (λ _ → op (i₂ (i₁ (get (λ s → pure (kv2 s s))))))

  eqPP : Equation Full (S × S) SVar
  eqPP = (λ{ (s1 , s2) → op (i₂ (i₁ (put s1 (op (i₂ (i₁ (put s2 (pure tv)))))))) })
         ≐ (λ{ (_ , s2) → op (i₂ (i₁ (put s2 (pure tv)))) })

  eqGQ-ok : respects {C = C} algD eqGQ
  eqGQ-ok ρ tt = refl

  eqPG-ok : respects {C = C} algD eqPG
  eqPG-ok ρ s = refl

  eqGP-ok : respects {C = C} algD eqGP
  eqGP-ok ρ tt = refl

  eqGG-ok : respects {C = C} algD eqGG
  eqGG-ok ρ tt = refl

  eqPP-ok : respects {C = C} algD eqPP
  eqPP-ok ρ (s1 , s2) = refl

  ----------------------------------------------------------------------
  -- Fil-love

  -- fopen p ; fclose ≡ pure    (for ALLE stier)
  eq-open-close : Equation Full String FV
  eq-open-close = (λ f → op (i₂ (i₂ (fopen f (op (i₂ (i₂ (fclose (pure tv)))))))))
                  ≐ (λ f → pure tv)

  eq-open-close-ok : respects {C = C} algD eq-open-close
  eq-open-close-ok ρ p = refl

  -- write s1 ; write s2 ≡ write s2
  eq-write-write : Equation Full (String × String) FV
  eq-write-write = (λ{ (s1 , s2) → op (i₂ (i₂ (fwrite s1 (op (i₂ (i₂ (fwrite s2 (pure tv)))))))) })
                   ≐ (λ{ (_ , s2) → op (i₂ (i₂ (fwrite s2 (pure tv)))) })

  eq-write-write-ok : respects {C = C} algD eq-write-write
  eq-write-write-ok ρ (s1 , s2) = refl

  -- write s ; read ≡ write s ; pure s
  eq-write-read : Equation Full String FV
  eq-write-read = (λ s → op (i₂ (i₂ (fwrite s (op (i₂ (i₂ (fread (λ r → pure (kr r)))))))))) 
                  ≐ (λ s → op (i₂ (i₂ (fwrite s (pure (kr s))))))

  eq-write-read-ok : respects {C = C} algD eq-write-read
  eq-write-read-ok ρ s = refl

  -- read ; t ≡ t     
  eq-read-ignore : Equation Full ⊤ FV
  eq-read-ignore = (λ _ → op (i₂ (i₂ (fread (λ _ → pure tv)))))
                  ≐ (λ _ → pure tv)

  eq-read-ignore-ok : respects {C = C} algD eq-read-ignore
  eq-read-ignore-ok ρ tt = refl


    -- read >>= write ≡ pure ()   
  eq-read-write : Equation Full ⊤ FV
  eq-read-write = (λ _ → op (i₂ (i₂ (fread (λ s → op (i₂ (i₂ (fwrite s (pure tv)))))))))
                ≐ (λ _ → pure tv)

  eq-read-write-ok : respects {C = C} algD eq-read-write
  eq-read-write-ok ρ tt = refl

  -- read >>= λ s. read >>= f s ≡ read >>= λ s. f s s
  eq-read-read : Equation Full ⊤ FV
  eq-read-read = (λ _ → op (i₂ (i₂ (fread (λ s → op (i₂ (i₂ (fread (λ s' → pure (kr2 s s'))))))))))
              ≐ (λ _ → op (i₂ (i₂ (fread (λ s → pure (kr2 s s))))))

  eq-read-read-ok : respects {C = C} algD eq-read-read
  eq-read-read-ok ρ tt = refl


  ----------------------------------------------------------------------
  -- Operationsformer (pladsholdere i eq7-9 og tensor-lovene)

  oGet : ∀ {K : Set₁} → (S → K) → Sg K
  oGet c = i₁ (get c)

  oPut : S → ∀ {K : Set₁} → (⊤ → K) → Sg K
  oPut s c = i₁ (put s (c tt))

  oFopen : String → ∀ {K : Set₁} → (⊤ → K) → Sg K
  oFopen p c = i₂ (fopen p (c tt))

  oFread : ∀ {K : Set₁} → (String → K) → Sg K
  oFread c = i₂ (fread c)

  oFwrite : String → ∀ {K : Set₁} → (⊤ → K) → Sg K
  oFwrite s c = i₂ (fwrite s (c tt))

  oFclose : ∀ {K : Set₁} → (⊤ → K) → Sg K
  oFclose c = i₂ (fclose (c tt))

  nGet : G.Natural S oGet
  nGet f c = refl
  nPut : ∀ s → G.Natural ⊤ (oPut s)
  nPut s f c = refl
  nFopen : ∀ p → G.Natural ⊤ (oFopen p)
  nFopen p f c = refl
  nFread : G.Natural String oFread
  nFread f c = refl
  nFwrite : ∀ s → G.Natural ⊤ (oFwrite s)
  nFwrite s f c = refl
  nFclose : G.Natural ⊤ oFclose
  nFclose f c = refl

  data StateAx : Theory Full where
    ax-gq : StateAx (liftΓ eqGQ)
    ax-pg : StateAx (liftΓ eqPG)
    ax-gp : StateAx (liftΓ eqGP)
    ax-gg : StateAx (liftΓ eqGG)
    ax-pp : StateAx (liftΓ eqPP)

  stateModel : Models StateAx {C = C} algD
  stateModel _ ax-gq = λ ρ t → eqGQ-ok ρ (lower t)
  stateModel _ ax-pg = λ ρ t → eqPG-ok ρ (lower t)
  stateModel _ ax-gp = λ ρ t → eqGP-ok ρ (lower t)
  stateModel _ ax-gg = λ ρ t → eqGG-ok ρ (lower t)
  stateModel _ ax-pp = λ ρ t → eqPP-ok ρ (lower t)

  data FileAx : Theory Full where
    ax-open-close  : FileAx (liftΓ eq-open-close)
    ax-write-write : FileAx (liftΓ eq-write-write)
    ax-write-read  : FileAx (liftΓ eq-write-read)
    ax-read-ignore : FileAx (liftΓ eq-read-ignore)
    ax-read-write  : FileAx (liftΓ eq-read-write)
    ax-read-read   : FileAx (liftΓ eq-read-read)

  fileModel : Models FileAx {C = C} algD
  fileModel _ ax-open-close  = λ ρ t → eq-open-close-ok ρ (lower t)
  fileModel _ ax-write-write = λ ρ t → eq-write-write-ok ρ (lower t)
  fileModel _ ax-write-read  = λ ρ t → eq-write-read-ok ρ (lower t)
  fileModel _ ax-read-ignore = λ ρ t → eq-read-ignore-ok ρ (lower t)
  fileModel _ ax-read-write  = λ ρ t → eq-read-write-ok ρ (lower t)
  fileModel _ ax-read-read   = λ ρ t → eq-read-read-ok ρ (lower t)

  ----------------------------------------------------------------------
  -- Exception-lovene eq1-eq9 mod den samlede algebra

  module ExcLaws (X : Set) (Y V : Set₁) where

    eq1-ok : respects {C = C} algD (G.eq1 X)
    eq1-ok = G.eq1-ok X

    eq2-ok : respects {C = C} algD (G.eq2 X)
    eq2-ok = G.eq2-ok X

    eq-end-through-ok : ∀ X W → respects {C = C} algD (G.eq-end-through X W)
    eq-end-through-ok = G.eq-end-through-ok

    -- eq3 (kræver WF), eq4, eq5, eq6
    open G.Bind X Y V public

    -- eq7-eq9 for hver operation
    module IGet                 = G.Inter S      oGet         nGet         X Y V
    module IPut    (s : S)      = G.Inter ⊤      (oPut s)     (nPut s)     X Y V
    module IFopen  (p : String) = G.Inter ⊤      (oFopen p)   (nFopen p)   X Y V
    module IFread               = G.Inter String oFread       nFread       X Y V
    module IFwrite (s : String) = G.Inter ⊤      (oFwrite s)  (nFwrite s)  X Y V
    module IFclose              = G.Inter ⊤      oFclose      nFclose      X Y V

  ----------------------------------------------------------------------
  -- Tensorlove: state-operationer kommuterer med fil-operationer.
  -- Hypotesen commD er refl i alle 8 tilfælde.

  module TensorLaws where
    module GetFopen  (p : String) = G.Comm S ⊤ oGet nGet (oFopen p)  (nFopen p)  (λ u → refl)
    module GetFread               = G.Comm S String oGet nGet oFread  nFread      (λ u → refl)
    module GetFwrite (s : String) = G.Comm S ⊤ oGet nGet (oFwrite s) (nFwrite s) (λ u → refl)
    module GetFclose              = G.Comm S ⊤ oGet nGet oFclose      nFclose     (λ u → refl)

    module PutFopen  (s : S) (p : String) = G.Comm ⊤ ⊤ (oPut s) (nPut s) (oFopen p)  (nFopen p)  (λ u → refl)
    module PutFread  (s : S)              = G.Comm ⊤ String (oPut s) (nPut s) oFread  nFread      (λ u → refl)
    module PutFwrite (s : S) (t : String) = G.Comm ⊤ ⊤ (oPut s) (nPut s) (oFwrite t) (nFwrite t) (λ u → refl)
    module PutFclose (s : S)              = G.Comm ⊤ ⊤ (oPut s) (nPut s) oFclose      nFclose     (λ u → refl)


  ----------------------------------------------------------------------
  -- Exc-teorien (love fra Gen). Γ : Set løftes med liftΓ.

  data ExcAx : Theory Full where
    ax-catch-end   : ∀ X       → ExcAx (liftΓ (G.eq1 X))
    ax-catch-throw : ∀ X       → ExcAx (liftΓ (G.eq2 X))
    ax-end-through : ∀ X W     → ExcAx (G.eq-end-through X W)
    ax-catch-bind  : ∀ X Y V   → ExcAx (G.Bind.eq3 X Y V)
    ax-bind-end    : ∀ X Y V   → ExcAx (G.Bind.eq4 X Y V)
    ax-throw-bind  : ∀ X Y V   → ExcAx (G.Bind.eq5 X Y V)
    ax-catch-distr : ∀ X Y V   → ExcAx (G.Bind.eq6 X Y V)

    -- catch/throw/end mod en vilkårlig state- eller fil-operation
    ax-catch-get    : ∀ X Y V     → ExcAx (liftΓ (ExcLaws.IGet.eq7 X Y V))
    ax-throw-get    : ∀ X Y V     → ExcAx (ExcLaws.IGet.eq8 X Y V)
    ax-end-get      : ∀ X Y V     → ExcAx (ExcLaws.IGet.eq9 X Y V)
    ax-catch-put    : ∀ X Y V s   → ExcAx (liftΓ (ExcLaws.IPut.eq7 X Y V s))
    ax-throw-put    : ∀ X Y V s   → ExcAx (ExcLaws.IPut.eq8 X Y V s)
    ax-end-put      : ∀ X Y V s   → ExcAx (ExcLaws.IPut.eq9 X Y V s)
    ax-catch-fopen  : ∀ X Y V p   → ExcAx (liftΓ (ExcLaws.IFopen.eq7 X Y V p))
    ax-throw-fopen  : ∀ X Y V p   → ExcAx (ExcLaws.IFopen.eq8 X Y V p)
    ax-end-fopen    : ∀ X Y V p   → ExcAx (ExcLaws.IFopen.eq9 X Y V p)
    ax-catch-fread  : ∀ X Y V     → ExcAx (liftΓ (ExcLaws.IFread.eq7 X Y V))
    ax-throw-fread  : ∀ X Y V     → ExcAx (ExcLaws.IFread.eq8 X Y V)
    ax-end-fread    : ∀ X Y V     → ExcAx (ExcLaws.IFread.eq9 X Y V)
    ax-catch-fwrite : ∀ X Y V s   → ExcAx (liftΓ (ExcLaws.IFwrite.eq7 X Y V s))
    ax-throw-fwrite : ∀ X Y V s   → ExcAx (ExcLaws.IFwrite.eq8 X Y V s)
    ax-end-fwrite   : ∀ X Y V s   → ExcAx (ExcLaws.IFwrite.eq9 X Y V s)
    ax-catch-fclose : ∀ X Y V     → ExcAx (liftΓ (ExcLaws.IFclose.eq7 X Y V))
    ax-throw-fclose : ∀ X Y V     → ExcAx (ExcLaws.IFclose.eq8 X Y V)
    ax-end-fclose   : ∀ X Y V     → ExcAx (ExcLaws.IFclose.eq9 X Y V)

  excModel : Models ExcAx {C = C} algD
  excModel _ (ax-catch-end X)         = λ ρ t → G.eq1-ok X ρ (lower t)
  excModel _ (ax-catch-throw X)       = λ ρ t → G.eq2-ok X ρ (lower t)
  excModel _ (ax-end-through X W)     = G.eq-end-through-ok X W
  excModel _ (ax-catch-bind X Y V)    = G.Bind.eq3-ok X Y V
  excModel _ (ax-bind-end X Y V)      = G.Bind.eq4-ok X Y V
  excModel _ (ax-throw-bind X Y V)    = G.Bind.eq5-ok X Y V
  excModel _ (ax-catch-distr X Y V)   = G.Bind.eq6-ok X Y V
  excModel _ (ax-catch-get X Y V)     = λ ρ t → ExcLaws.IGet.eq7-ok X Y V ρ (lower t)
  excModel _ (ax-throw-get X Y V)     = ExcLaws.IGet.eq8-ok X Y V
  excModel _ (ax-end-get X Y V)       = ExcLaws.IGet.eq9-ok X Y V
  excModel _ (ax-catch-put X Y V s)   = λ ρ t → ExcLaws.IPut.eq7-ok X Y V s ρ (lower t)
  excModel _ (ax-throw-put X Y V s)   = ExcLaws.IPut.eq8-ok X Y V s
  excModel _ (ax-end-put X Y V s)     = ExcLaws.IPut.eq9-ok X Y V s
  excModel _ (ax-catch-fopen X Y V p) = λ ρ t → ExcLaws.IFopen.eq7-ok X Y V p ρ (lower t)
  excModel _ (ax-throw-fopen X Y V p) = ExcLaws.IFopen.eq8-ok X Y V p
  excModel _ (ax-end-fopen X Y V p)   = ExcLaws.IFopen.eq9-ok X Y V p
  excModel _ (ax-catch-fread X Y V)   = λ ρ t → ExcLaws.IFread.eq7-ok X Y V ρ (lower t)
  excModel _ (ax-throw-fread X Y V)   = ExcLaws.IFread.eq8-ok X Y V
  excModel _ (ax-end-fread X Y V)     = ExcLaws.IFread.eq9-ok X Y V
  excModel _ (ax-catch-fwrite X Y V s)= λ ρ t → ExcLaws.IFwrite.eq7-ok X Y V s ρ (lower t)
  excModel _ (ax-throw-fwrite X Y V s)= ExcLaws.IFwrite.eq8-ok X Y V s
  excModel _ (ax-end-fwrite X Y V s)  = ExcLaws.IFwrite.eq9-ok X Y V s
  excModel _ (ax-catch-fclose X Y V)  = λ ρ t → ExcLaws.IFclose.eq7-ok X Y V ρ (lower t)
  excModel _ (ax-throw-fclose X Y V)  = ExcLaws.IFclose.eq8-ok X Y V
  excModel _ (ax-end-fclose X Y V)    = ExcLaws.IFclose.eq9-ok X Y V

  ----------------------------------------------------------------------
  -- Kommutationslove (tensorens ekstra love)

  data CommSF : Theory Full where
    ax-get-fopen  : ∀ p     → CommSF (liftΓ (TensorLaws.GetFopen.eqComm p))
    ax-get-fread  :           CommSF (liftΓ TensorLaws.GetFread.eqComm)
    ax-get-fwrite : ∀ s     → CommSF (liftΓ (TensorLaws.GetFwrite.eqComm s))
    ax-get-fclose :           CommSF (liftΓ TensorLaws.GetFclose.eqComm)
    ax-put-fopen  : ∀ s p   → CommSF (liftΓ (TensorLaws.PutFopen.eqComm s p))
    ax-put-fread  : ∀ s     → CommSF (liftΓ (TensorLaws.PutFread.eqComm s))
    ax-put-fwrite : ∀ s t   → CommSF (liftΓ (TensorLaws.PutFwrite.eqComm s t))
    ax-put-fclose : ∀ s     → CommSF (liftΓ (TensorLaws.PutFclose.eqComm s))

  commSFModel : Models CommSF {C = C} algD
  commSFModel _ (ax-get-fopen p)    = λ ρ t → TensorLaws.GetFopen.eqComm-ok p ρ (lower t)
  commSFModel _ ax-get-fread        = λ ρ t → TensorLaws.GetFread.eqComm-ok ρ (lower t)
  commSFModel _ (ax-get-fwrite s)   = λ ρ t → TensorLaws.GetFwrite.eqComm-ok s ρ (lower t)
  commSFModel _ ax-get-fclose       = λ ρ t → TensorLaws.GetFclose.eqComm-ok ρ (lower t)
  commSFModel _ (ax-put-fopen s p)  = λ ρ t → TensorLaws.PutFopen.eqComm-ok s p ρ (lower t)
  commSFModel _ (ax-put-fread s)    = λ ρ t → TensorLaws.PutFread.eqComm-ok s ρ (lower t)
  commSFModel _ (ax-put-fwrite s u) = λ ρ t → TensorLaws.PutFwrite.eqComm-ok s u ρ (lower t)
  commSFModel _ (ax-put-fclose s)   = λ ρ t → TensorLaws.PutFclose.eqComm-ok s ρ (lower t)

  ----------------------------------------------------------------------
  -- Tensor og kombineret teori

  StateFile : Theory Full
  StateFile = StateAx ⊗⟨ CommSF ⟩ FileAx

  stateFileModel : Models StateFile {C = C} algD
  stateFileModel = ⊗-model StateAx FileAx CommSF stateModel fileModel commSFModel

  CombAx : Theory Full
  CombAx = ExcAx ∪ StateFile

  combModel : Models CombAx {C = C} algD
  combModel = ∪-model ExcAx StateFile excModel stateFileModel


module FileExample where
  open FileAlg ℕ ⊤₁
  open EquivalentComputations CombAx   

  genF : ⊤₁ → C
  genF x = λ hd s m → (just x , s) , m

  runF : Free Full ⊤₁ → D
  runF t = fold genF algD t (λ s m → (nothing , s) , m)

  -- throw i kroppen
  program1 : Free Full ⊤₁
  program1 =
    op (i₂ (i₂ (fopen "f"
      (op (i₁ (catch {A = ⊤}
        (λ j → op (i₂ (i₂ (fwrite "GoodMorning" (op (i₁ throw))))))
        (pure tt₁)
        (λ _ → op (i₂ (i₂ (fclose (pure tt₁)))))))
      >>= λ _ →
        op (i₂ (i₂ (fopen "ff"
          (op (i₂ (i₂ (fwrite "hello"
            (op (i₂ (i₂ (fclose (pure tt₁))))))))))))))))

  -- end j tt i kroppen
  program2 : Free Full ⊤₁
  program2 =
    op (i₂ (i₂ (fopen "f"
      (op (i₁ (catch {A = ⊤}
        (λ j → op (i₂ (i₂ (fwrite "GoodMorning" (op (i₁ (end j tt)))))))
        (pure tt₁)
        (λ _ → op (i₂ (i₂ (fclose (pure tt₁)))))))
      >>= λ _ →
        op (i₂ (i₂ (fopen "ff"
          (op (i₂ (i₂ (fwrite "hello"
            (op (i₂ (i₂ (fclose (pure tt₁))))))))))))))))

  test-leak : runF program1 0 "init" ≡ ((just tt₁ , 0) , "hello")
  test-leak = refl

  test-good : runF program2 0 "init" ≡ ((just tt₁ , 0) , "hello")
  test-good = refl


  prog-two-writes : Free Full ⊤₁
  prog-two-writes =
    op (i₂ (i₂ (fopen "f"
      (op (i₂ (i₂ (fwrite "Goodmorning"
        (op (i₂ (i₂ (fwrite "hello"
          (op (i₂ (i₂ (fclose (pure tt₁))))))))))))))))

  prog-one-write : Free Full ⊤₁
  prog-one-write =
    op (i₂ (i₂ (fopen "f"
      (op (i₂ (i₂ (fwrite "hello"
        (op (i₂ (i₂ (fclose (pure tt₁))))))))))))

  equiv-writes : prog-two-writes ~ prog-one-write
  equiv-writes =
    ~cong {m = op (i₂ (i₂ (fopen "f" (pure tt₁))))}
          ~refl
          (λ _ →
            ~cong {k = λ _ → op (i₂ (i₂ (fclose (pure tt₁))))}
                  (~eq (inj₂ (inj₁ (inj₂ ax-write-write)))
                       (lift ("Goodmorning" , "hello")))
                  (λ _ → ~refl))