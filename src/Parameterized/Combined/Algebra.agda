module Parameterized.Combined.Algebra where

open import Data.Maybe         using (Maybe; just; nothing)
open import Data.String        using (String)
open import Data.Product       using (_×_; _,_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Parameterized.Core.IndexedFree
open import Parameterized.Core.Lawful
open import Parameterized.Effects.State
open import Parameterized.Effects.File
open import Parameterized.Effects.Exception

record ⊤₁ : Set₁ where
  constructor tt₁

record ProjInjIndep {I A B : Set} (proj-a : I → A) (inj-b : I → B → I) : Set where
  field proj-inj : ∀ i v → proj-a (inj-b i v) ≡ proj-a i

record InjInjComm {I A B : Set} (inj-a : I → A → I) (inj-b : I → B → I) : Set where
  field inj-comm : ∀ i w v → inj-a (inj-b i v) w ≡ inj-b (inj-a i w) v

module CombinedAlgebra (I : Set) (A : Set₁) where

  StateFileSig : (I → I → Set₁) → (I → I → Set₁)
  StateFileSig = StateOp {I} + FileOpS {I}

  fSg : Functor StateFileSig
  fSg = Functor+ ⦃ fState ⦄ ⦃ fFile ⦄

  lawfulSg : Lawful StateFileSig ⦃ fSg ⦄
  lawfulSg = lawful+ ⦃ fState ⦄ ⦃ fFile ⦄ lawfulState lawfulFile

  ResultState : Set₁
  ResultState = Maybe A × I

  FileCarrier : I → Set₁
  FileCarrier _ = String → ResultState × String

  αD : ∀ {a j} → StateFileSig (λ i _ → FileCarrier i) a j → FileCarrier a
  αD {a} (i₁ (get  proj k)) = k (proj a)
  αD (i₁ (put  inj val k))   = k
  αD {a} {j} (i₂ f)        = algFile {I} {ResultState} {a} {j} f

  -- open InteractionTheory

  module G = Gen StateFileSig ⦃ fSg ⦄ lawfulSg FileCarrier αD
    
  -- module Interactions where

  --   -- get : fortsættelsen starter i samme tilstand
  --   module IGet {a : Set} (proj : ProjL I a) (i m j : I) (X : Set) =
  --     G.Inter a i i m j
  --       (λ {K} {j'} c → i₁ (get  proj c))
  --       (λ f c → refl) X

  --   -- put : fortsættelsen starter i inj i₀ v
  --   module IPut {a : Set} (inj : InjL I a I) (v : a) (i m j : I) (X : Set) =
  --     G.Inter ⊤ i (inj i v) m j
  --       (λ {K} {j'} c → i₁ (put  inj v (c tt)))
  --       (λ f c → refl) X

  --   -- fopen: kræver getOC i₀ ≡ Closed, fortsættelsen starter i injₒ i₀ SOpen
  --   module IFopen (getOC : ProjF I) (i : I) (p : getOC i ≡ Closed)
  --                 (injₒ : InjF I Open I) (f : String) (m j : I) (X : Set) =
  --     G.Inter ⊤ i (injₒ i SOpen) m j
  --       (λ {K} {j'} c → i₂ (fopen getOC p injₒ f (c tt)))
  --       (λ g c → refl) X

  --   -- fread: kræver getOC i₀ ≡ Open, fortsættelsen får en String
  --   module IFread (getOC : ProjF I) (i : I) (p : getOC i ≡ Open) (m j : I) (X : Set) =
  --     G.Inter String i i m j
  --       (λ {K} {j'} c → i₂ (fread getOC p c))
  --       (λ f c → refl) X

  --   -- fwrite
  --   module IFwrite (getOC : ProjF I) (i : I) (p : getOC i ≡ Open) (s : String)
  --                  (m j : I) (X : Set) =
  --     G.Inter ⊤ i i m j
  --       (λ {K} {j'} c → i₂ (fwrite getOC p s (c tt)))
  --       (λ f c → refl) X

  --   -- fclose: fortsættelsen starter i injc i₀ SClosed
  --   module IFclose (getOC : ProjF I) (i : I) (p : getOC i ≡ Open)
  --                  (injc : InjF I Closed I) (m j : I) (X : Set) =
  --     G.Inter ⊤ i (injc i SClosed) m j
  --       (λ {K} {j'} c → i₂ (fclose getOC p injc (c tt)))
  --       (λ f c → refl) X

  -- Combined Signature af Exj + StateFileSignature
  Full : (I → I → Set₁) → (I → I → Set₁)
  Full = G.S

  fFull : Functor Full
  fFull = Functor+ ⦃ fExc ⦄ ⦃ fSg ⦄

  Continuation : I → I → Set₁
  Continuation = G.C

  algD : ∀ {a j} → Full Continuation a j → Continuation a j
  algD = G.algE

  foldWithGen : ∀ {B : Set₁} {j : I} → (B → Continuation j j) → ∀ {i} → Free Full B i j → Continuation i j
  foldWithGen {j = j} gen p = fold {Σ = Full} {C = Continuation} ⦃ fFull ⦄ {j = j} gen algD p

  ClosedProg : I → I → Set₁
  ClosedProg j x = Free Full ⊥₁ x j

  ClosedProgFromAny : I → Set₁
  ClosedProgFromAny j = (x : I) → ClosedProg j x

  genD : ∀ {j} → A → Continuation j j
  genD {j} x = λ hd m → (just x , j) , m

  runD : ∀ {i j} → Free Full A i j → FileCarrier i
  runD {j = j} t = fold {C = Continuation} ⦃ fFull ⦄ {j = j} (genD {j = j}) algD t (λ s m → (nothing , s) , m)