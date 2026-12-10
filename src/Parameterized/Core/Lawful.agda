module Parameterized.Core.Lawful where

open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Parameterized.Core.IndexedFree
open Functor ⦃...⦄

-- Det Gen skal vide om en signatur-funktor Σ udover at den er en Functor:
--  Pos x           : indeksmængden for børnene i x
--  ix x p          : startindekset for barnet på plads p
--  child x p       : barnet på plads p
--  fmap-id         : fmap bevarer identiteten
--  fmap-∘          : fmap bevarer komposition
--  fmap-cong-child : fmap h₁ x ≡ fmap h₂ x, hvis h₁ og h₂ er ens på alle børn
record Lawful {I : Set} (Σ : (I → I → Set₁) → (I → I → Set₁))
              ⦃ _ : Functor Σ ⦄ : Set₂ where
  field
    Pos     : ∀ {X : I → I → Set₁} {i j} → Σ X i j → Set₁
    ix      : ∀ {X : I → I → Set₁} {i j} (x : Σ X i j) → Pos x → I
    child   : ∀ {X : I → I → Set₁} {i j} (x : Σ X i j) (p : Pos x) → X (ix x p) j

    fmap-id : ∀ {X : I → I → Set₁} {i j} (x : Σ X i j)
            → fmap {X = X} {Y = X} {j = j} {j' = j} (λ v → v) x ≡ x

    fmap-∘  : ∀ {X Y Z : I → I → Set₁} {j j' j''}
              (g : ∀ {i} → Y i j' → Z i j'')
              (f : ∀ {i} → X i j → Y i j')
              {i} (x : Σ X i j)
            → fmap {X = Y} {Y = Z} {j = j'} {j' = j''} g
                (fmap {X = X} {Y = Y} {j = j} {j' = j'} f x)
              ≡ fmap {X = X} {Y = Z} {j = j} {j' = j''} (λ {a} v → g (f v)) x

    fmap-cong-child : ∀ {X Y : I → I → Set₁} {j j'}
              (h₁ h₂ : ∀ {i} → X i j → Y i j')
              {i} (x : Σ X i j)
            → (∀ p → h₁ (child x p) ≡ h₂ (child x p))
            → fmap {X = X} {Y = Y} {j = j} {j' = j'} h₁ x
              ≡ fmap {X = X} {Y = Y} {j = j} {j' = j'} h₂ x

-- Summen af to lovlige funktorer er lovlig
lawful+ : ∀ {I : Set} {F G : (I → I → Set₁) → (I → I → Set₁)}
            ⦃ fF : Functor F ⦄ ⦃ fG : Functor G ⦄
        → Lawful F → Lawful G → Lawful (F + G)
lawful+ {I = I} {F = F} {G = G} ⦃ fF ⦄ ⦃ fG ⦄ lF lG = record
  { Pos             = Pos+
  ; ix              = ix+
  ; child           = child+
  ; fmap-id         = fmap-id+
  ; fmap-∘          = fmap-∘+
  ; fmap-cong-child = fmap-cong+
  }
  where
    module LF = Lawful lF
    module LG = Lawful lG

    Pos+ : ∀ {X : I → I → Set₁} {i j} → (F + G) X i j → Set₁
    Pos+ (i₁ x) = LF.Pos x
    Pos+ (i₂ y) = LG.Pos y

    ix+ : ∀ {X : I → I → Set₁} {i j} (x : (F + G) X i j) → Pos+ x → I
    ix+ (i₁ x) p = LF.ix x p
    ix+ (i₂ y) p = LG.ix y p

    child+ : ∀ {X : I → I → Set₁} {i j} (x : (F + G) X i j) (p : Pos+ x) → X (ix+ x p) j
    child+ (i₁ x) p = LF.child x p
    child+ (i₂ y) p = LG.child y p

    fmap-id+ : ∀ {X : I → I → Set₁} {i j} (x : (F + G) X i j)
             → fmap {X = X} {Y = X} {j = j} {j' = j} (λ v → v) x ≡ x
    fmap-id+ (i₁ x) = cong i₁ (LF.fmap-id x)
    fmap-id+ (i₂ y) = cong i₂ (LG.fmap-id y)

    fmap-∘+ : ∀ {X Y Z : I → I → Set₁} {j j' j''}
              (g : ∀ {i} → Y i j' → Z i j'')
              (f : ∀ {i} → X i j → Y i j')
              {i} (x : (F + G) X i j)
            → fmap {X = Y} {Y = Z} {j = j'} {j' = j''} g
                (fmap {X = X} {Y = Y} {j = j} {j' = j'} f x)
              ≡ fmap {X = X} {Y = Z} {j = j} {j' = j''} (λ {a} v → g (f v)) x
    fmap-∘+ {X} {Y} {Z} {j} {j'} {j''} g f {i} (i₁ x) =
      cong i₁ (LF.fmap-∘ {X} {Y} {Z} {j} {j'} {j''} g f {i} x)
    fmap-∘+ {X} {Y} {Z} {j} {j'} {j''} g f {i} (i₂ y) =
      cong i₂ (LG.fmap-∘ {X} {Y} {Z} {j} {j'} {j''} g f {i} y)

    fmap-cong+ : ∀ {X Y : I → I → Set₁} {j j'}
              (h₁ h₂ : ∀ {i} → X i j → Y i j')
              {i} (x : (F + G) X i j)
            → (∀ p → h₁ (child+ x p) ≡ h₂ (child+ x p))
            → fmap {X = X} {Y = Y} {j = j} {j' = j'} h₁ x
              ≡ fmap {X = X} {Y = Y} {j = j} {j' = j'} h₂ x
    fmap-cong+ {X} {Y} {j} {j'} h₁ h₂ {i} (i₁ x) c =
      cong i₁ (LF.fmap-cong-child {X} {Y} {j} {j'} h₁ h₂ {i} x c)
    fmap-cong+ {X} {Y} {j} {j'} h₁ h₂ {i} (i₂ y) c =
      cong i₂ (LG.fmap-cong-child {X} {Y} {j} {j'} h₁ h₂ {i} y c)