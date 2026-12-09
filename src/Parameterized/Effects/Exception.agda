module Parameterized.Effects.Exception where

open import Data.Unit using (⊤; tt)
open import Data.Maybe using (Maybe; just)
open import Level using (suc; zero; Lift; lift)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Data.Product using (_×_; _,_)

open import Parameterized.Core.IndexedFree
open import Parameterized.Core.Lawful
open Functor ⦃...⦄

  -- Hjælpere
cong₃ : ∀ {A B C′ E : Set₁} (f : A → B → C′ → E) {x y : A} {u v : B} {s t : C′}
      → x ≡ y → u ≡ v → s ≡ t → f x u s ≡ f y v t
cong₃ f refl refl refl = refl

-- Tom type i Set₁: generatorerne i Free er ubrugte, fordi alle "variable"
-- (handler, fortsættelser, ...) ligger i miljøet Γ som Free-programmer.
data ⊥₁ : Set₁ where


-- Exc: J k A = et hop fra tilstand k med en A
data Exc {I : Set} (J : I → Set → Set₁) (K : I → I → Set₁) : I → I → Set₁ where
  throw : ∀ {i j} → Exc J K i j
  end   : ∀ {k j} {A : Set} → J k A → A → Exc J K k j
  catch : ∀ {i j k} {A : Set} → (J k A → K i j) → ((s : I) → K s j) → (A → K k j) → Exc J K i j


instance
  fExc : ∀ {I} {J : I → Set → Set₁} → Functor (Exc J)
  fExc = record { fmap = λ where
    f (throw)       →  throw
    f (end l x)     →  end l x
    f (catch p h k) →  catch (λ l → f (p l)) (λ s → f (h s)) (λ x → f (k x))}


------------------------------------------------------------------------
-- Algebra for Exc

-- hop til en fortsættelse, der starter i k, tager en A og slutter i j₀
JΣ : ∀ {I} → ((I → I → Set₁) → (I → I → Set₁)) → Set₁ → I → I → Set → Set₁
JΣ Σ R j₀ k A = A → Free Σ (Maybe R) k j₀

T : ∀ {I} → (Σ : (I → I → Set₁) → (I → I → Set₁)) → Set₁ → I → I → Set₁
T Σ A i j = Free Σ (Maybe A) i j

-- givet en handler, der kan køres fra enhver fejltilstand s og slutter i j,
-- får vi en beregning fra i til j
H : ∀ {I} → (Σ : (I → I → Set₁) → (I → I → Set₁)) → Set₁ → I → I → Set₁
H {I} Σ A i j = ((s : I) → T Σ A s j) → T Σ A i j

genH : ∀ {I} {Σ : (I → I → Set₁) → (I → I → Set₁)} {A : Set₁} {i : I}
     → A → H Σ A i i
genH x = λ hd → pure (just x)

algH : ∀ {I} {Σ : (I → I → Set₁) → (I → I → Set₁)} {A : Set₁} ⦃ _ : Functor Σ ⦄ {j₀ : I}
     → ∀ {i} → (Exc (JΣ Σ A j₀) + Σ) (H Σ A) i j₀ → H Σ A i j₀
algH {i = i} (i₁ throw) = λ hd → hd i
algH (i₁ (end l x))     = λ hd → l x
algH (i₁ (catch p h k)) = λ hd → p (λ x → k x hd) (λ s → h s hd)
algH (i₂ x)             = λ hd → op (fmap (λ m → m hd) x)

-- den yderste throw bliver til abort
hexc : ∀ {I} {Σ' : (I → I → Set₁) → (I → I → Set₁)} {A : Set₁} ⦃ _ : Functor Σ' ⦄
     → ∀ {i j} → Free (Exc (JΣ (Abort + Σ') A j) + (Abort + Σ')) A i j
     → T (Abort + Σ') A i j
hexc {Σ' = Σ'} {A = A} m =
  fold {C = H (Abort + Σ') A} genH algH m (λ s → op (i₁ abort))

------------------------------------------------------------------------

module Gen {I : Set}
           (Σ : (I → I → Set₁) → (I → I → Set₁)) ⦃ fΣ : Functor Σ ⦄
           (L : Lawful Σ)
           (D : I → Set₁)                        
           (αD : ∀ {a j} → Σ (λ i _ → D i) a j → D a) where

  open Lawful L
  -- D som konstant familie (slutindekset bruges ikke)
  Dc : I → I → Set₁
  Dc i _ = D i

  -- Jump function
  J : I → Set → Set₁
  J k X = X → D k                                 -- uafhængig af j

  -- Combined Signature
  S : (I → I → Set₁) → (I → I → Set₁)
  S = Exc J + Σ

  -- The Carrier Algebra
  C : I → I → Set₁
  C i j = ((s : I) → D s) → D i



  ap : ((s : I) → D s) → ∀ {a j} → C a j → D a
  ap hd m = m hd

  algE : ∀ {i j} → S C i j → C i j                -- nu for alle j
  algE {i} (i₁ throw)     = λ hd → hd i
  algE (i₁ (end l x))     = λ hd → l x
  algE (i₁ (catch p h k)) = λ hd → p (λ x → k x hd) (λ s → h s hd)
  algE {i} {j} (i₂ x) = λ hd → αD {j = j} (fmap {Y = Dc} {j' = j} (λ {a} m → m hd) x)
  -- algE (i₂ x)             = λ hd → αD (fmap (λ {a} m → m hd) x)

  -- fold af et Free-program med generatortolkning gen
  F : ∀ {B : Set₁} {j : I} → (B → C j j) → ∀ {i} → Free S B i j → C i j
  F {j = j} gen p = fold {Σ = S} {C = C} {j = j} gen algE p


  -- bind for S
  infixl 1 _>>=S_
  _>>=S_ : ∀ {B R : Set₁} {i k j : I}
         → Free S R i k → (R → Free S B k j) → Free S B i j
  m >>=S f = _>>=_ {Σ = S} m f

  -- Lovlighed af S = Exc J + Σ: Σ er givet, Exc J skal bevises
  AllExc : ∀ {X : I → I → Set₁} {i j}
         → (∀ {a} → X a j → Set₁) → Exc J X i j → Set₁
  AllExc Q throw         = Lift (suc zero) ⊤
  AllExc Q (end l x)     = Lift (suc zero) ⊤
  AllExc Q (catch p h k) = (∀ ℓ → Q (p ℓ)) × (∀ s → Q (h s)) × (∀ a → Q (k a))

  fmap-∘Exc : ∀ {X Y Z : I → I → Set₁} {j j' j''}
              (g : ∀ {i} → Y i j' → Z i j'')
              (f : ∀ {i} → X i j → Y i j')
              {i} (x : Exc J X i j)
            → fmap {F = Exc J} {X = Y} {Y = Z} {j = j'} {j' = j''} g
                (fmap {F = Exc J} {X = X} {Y = Y} {j = j} {j' = j'} f x)
              ≡ fmap {F = Exc J} {X = X} {Y = Z} {j = j} {j' = j''} (λ {a} v → g (f v)) x
  fmap-∘Exc g f throw         = refl
  fmap-∘Exc g f (end l x)     = refl
  fmap-∘Exc g f (catch p h k) = refl

  all-congExc : ∀ {X Y : I → I → Set₁} {j j'}
                (Q : ∀ {a} → X a j → Set₁)
                (h₁ h₂ : ∀ {i} → X i j → Y i j')
                {i} (x : Exc J X i j)
              → AllExc {X = X} {i} {j} Q x
              → (∀ {a} (v : X a j) → Q {a} v → h₁ {a} v ≡ h₂ {a} v)
              → fmap {F = Exc J} {X = X} {Y = Y} {j = j} {j' = j'} h₁ x
                ≡ fmap {F = Exc J} {X = X} {Y = Y} {j = j} {j' = j'} h₂ x
  all-congExc Q h₁ h₂ throw         _              c = refl
  all-congExc Q h₁ h₂ (end l x)     _              c = refl
  all-congExc Q h₁ h₂ (catch p h k) (ap , ah , ak) c =
    cong₃ catch
      (funext (λ ℓ → c (p ℓ) (ap ℓ)))
      (funext (λ s → c (h s) (ah s)))
      (funext (λ a → c (k a) (ak a)))

  lawfulExc : Lawful (Exc J)
  lawfulExc = record
    { All      = AllExc
    ; fmap-∘   = fmap-∘Exc
    ; all-cong = all-congExc
    }

  lawfulS : Lawful S
  lawfulS = lawful+ lawfulExc L

  -- Miljøtyper: variablene fra før er nu programmer i Γ
  -- handler, der kan køres fra enhver fejltilstand s
  Hd : I → Set₁
  Hd j = (s : I) → Free S ⊥₁ s j

  -- fortsættelse, der starter i m og tager en X
  Kont : Set → I → I → Set₁
  Kont X m j = X → Free S ⊥₁ m j





