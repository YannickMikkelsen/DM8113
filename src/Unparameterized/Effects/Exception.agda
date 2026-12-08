module Unparameterized.Effects.Exception where

open import Data.Maybe using (Maybe; just; nothing)
open import Data.Unit using (⊤; tt)
open import Level using (suc; zero; Lift; lift)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Data.Product using (_×_; _,_)

open import Unparameterized.Core.Free
open import Unparameterized.Core.Lawful
open Functor ⦃...⦄

cong₃ : ∀ {a b c d} {A : Set a} {B : Set b} {C : Set c} {D : Set d}
        (f : A → B → C → D) {x y : A} {u v : B} {s t : C}
      → x ≡ y → u ≡ v → s ≡ t → f x u s ≡ f y v t
cong₃ f refl refl refl = refl

data Exc (J : Set → Set₁) (K : Set₁) : Set₁ where
  throw : Exc J K
  end   : {A : Set} → J A → A → Exc J K
  catch : {A : Set} → (J A → K) → K → (A → K) → Exc J K

instance
  fExc : ∀ {J} → Functor (Exc J)
  fExc = record { fmap = λ where
    f (throw)       → throw
    f (end j x)     → end j x
    f (catch b h k) → catch (λ j → f (b j)) (f h) (λ x → f (k x)) }

------------------------------------------------------------------------
-- Algebra for Exc


JΣ : (Σ : Set₁ → Set₁) → (R : Set₁) → Set → Set₁
JΣ Σ R X = X → Free Σ (Maybe R)

H : (Σ : Set₁ → Set₁) → Set₁ → Set₁
H Σ A = Free Σ (Maybe A) → Free Σ (Maybe A)



genH : ∀ {Σ A} → A → H Σ A
genH x = λ hd → pure (just x)

algH : ∀ {Σ A} ⦃ _ : Functor Σ ⦄ → (Exc (JΣ Σ A) + Σ) (H Σ A) → H Σ A
algH (i₁ throw)       = λ hd → hd
algH (i₁ (end j x))   = λ hd → j x
algH (i₁ (catch p h k)) = λ hd → p (λ x → k x hd) (h hd)
algH (i₂ x)           = λ hd → op (fmap (λ m → m hd) x)

hexc' : ∀ {Σ A} ⦃ _ : Functor Σ ⦄ → Free (Exc (JΣ Σ A) + Σ) A → Free Σ (Maybe A)
hexc' m = fold genH algH m (pure nothing)
------------------------------------------------------------------------


-- Gen er nu parametriseret over en vilkårlig funktor Σ
module Gen (Σ : Set₁ → Set₁) 
           ⦃ fΣ : Functor Σ ⦄
           (L : Lawful Σ)
           (D : Set₁) 
           (αD : Σ D → D) where

  open Lawful L

  J : Set → Set₁
  J X = X → D

  S : Set₁ → Set₁
  S = Exc J + Σ

  -- bærertypen: "kør med en given handler-fortsættelse hd"
  Continuation : Set₁
  Continuation = D → D

  -- Exc-algebraen. Alt andet (i₂) sendes videre til αD.
  algE : S Continuation → Continuation
  algE (i₁ throw)         = λ hd → hd
  algE (i₁ (end j x))     = λ hd → j x
  algE (i₁ (catch p h k)) = λ hd → p (λ x → k x hd) (h hd)
  algE (i₂ x)             = λ hd → αD (fmap (λ m → m hd) x)

  ----------------------------------------------------------------------
  -- Kerne-ligninger for catch, end og throw

  data CVar (X : Set) : Set₁ where
    hv : CVar X
    kv : X → CVar X

  catch-end : (X : Set) → Equation S X (CVar X)
  catch-end X = (λ x → op (i₁ (catch (λ j → op (i₁ (end j x))) (pure hv) λ a → pure (kv a))))
                ≐ (λ x → pure (kv x))

  catch-end-ok : ∀ X → respects {C = Continuation} algE (catch-end X)
  catch-end-ok X ρ t = refl

  catch-throw : (X : Set) → Equation S ⊤ (CVar X)
  catch-throw X = (λ x → op (i₁ (catch (λ j → op (i₁ throw)) (pure hv) λ a → pure (kv a))))
                  ≐ (λ x → pure hv)

  catch-throw-ok : ∀ X → respects {C = Continuation} algE (catch-throw X)
  catch-throw-ok X ρ t = refl

  -- catch (λ _ → end i x) h k ≡ end i x    i ≠ j, dvs. j forekommer ikke i kroppen
  end-through : (X W : Set) → Equation S (J W × W) (CVar X)
  end-through X W = (λ (i , x) → op (i₁ (catch (λ _ → op (i₁ (end i x))) (pure hv) λ a → pure (kv a))))
                    ≐ (λ (i , x) → op (i₁ (end i x)))

  end-through-ok : ∀ X W → respects {C = Continuation} algE (end-through X W)
  end-through-ok X W ρ t = refl

  ----------------------------------------------------------------------
  -- Hjælpelemmaer

  fold-op₂ : ∀ {R Z : Set₁} (g : Z → Continuation) (f : R → Free S Z) (x : Σ (Free S R)) (hd : D)
           → fold g algE (op (i₂ x) >>= f) hd
           ≡ αD (fmap (λ a → fold g algE (a >>= f) hd) x)
  fold-op₂ g f x hd = cong αD
    (trans (fmap-∘ (λ (m : Continuation) → m hd) (fold g algE) (fmap (λ a → a >>= f) x))
           (fmap-∘ (λ b → fold g algE b hd) (λ a → a >>= f) x))

  Natural : (B : Set) → (∀ {K : Set₁} → (B → K) → Σ K) → Set₂
  Natural B o = ∀ {K L : Set₁} (f : K → L) (c : B → K)
              → fmap f (o c) ≡ o (λ b → f (c b))

  module Op (B : Set) (o : ∀ {K : Set₁} → (B → K) → Σ K) (nat : Natural B o) where

    fold-o : ∀ {Z : Set₁} (g : Z → Continuation) (c : B → Free S Z) (hd : D)
           → fold g algE (op (i₂ (o c))) hd ≡ αD (o (λ b → fold g algE (c b) hd))
    fold-o g cont hd =
      cong αD (trans (cong (fmap (λ (m : Continuation) → m hd)) (nat (fold g algE) cont))
                     (nat (λ (m : Continuation) → m hd) (λ b → fold g algE (cont b))))

  ----------------------------------------------------------------------
  -- Bind-ligninger: end-bind, throw-bind, catch-distr og catch-bind

  module Bind (X : Set) (Y V : Set₁) where

    end-bind : Equation S (J X × X × (Y → Free S V)) V
    end-bind = (λ{ (j , x , f) → (op (i₁ (end j x))) >>= f })
               ≐ (λ{ (j , x , f) → op (i₁ (end j x)) })

    end-bind-ok : respects {C = Continuation} algE end-bind
    end-bind-ok ρ (j , x , f) = refl

    throw-bind : Equation S (Y → Free S V) V
    throw-bind = (λ f → (op (i₁ throw)) >>= f) ≐ λ f → op (i₁ throw)

    throw-bind-ok : respects {C = Continuation} algE throw-bind
    throw-bind-ok ρ f = refl

    catch-distr : Equation S ((J X → Free S Y) × Free S Y × (X → Free S Y) × (Y → Free S V)) V
    catch-distr = (λ{ (p , h , k , f) → op (i₁ (catch p h k)) >>= f })
                  ≐ λ{ (p , h , k , f) → op (i₁ (catch (λ j → (p j) >>= f) (h >>= f) λ a → (k a) >>= f)) }

    catch-distr-ok : respects {C = Continuation} algE catch-distr
    catch-distr-ok ρ (p , h , k , f) = refl

    {-# NO_POSITIVITY_CHECK #-}
    data NoPure {R : Set₁} : Free S R → Set₁ where
      np-throw : NoPure (op (i₁ throw))
      np-end   : ∀ {W} (j : J W) (y : W) → NoPure (op (i₁ (end j y)))
      np-op    : (x : Σ (Free S R)) → All NoPure x → NoPure (op (i₂ x))
      np-catch : ∀ {W} (p : J W → Free S R) (h : Free S R) (k : W → Free S R)
               → (∀ j → NoPure (p j)) → NoPure h → (∀ a → NoPure (k a))
               → NoPure (op (i₁ (catch p h k)))

    {-# NO_POSITIVITY_CHECK #-}
    data WF {R : Set₁} : Free S R → Set₁ where
      wf-pure  : ∀ y → WF (pure y)
      wf-throw : WF (op (i₁ throw))
      wf-end   : ∀ {W} (j : J W) (y : W) → WF (op (i₁ (end j y)))
      wf-op    : (x : Σ (Free S R)) → All WF x → WF (op (i₂ x))
      wf-catch : ∀ {W} (p : J W → Free S R) (h : Free S R) (k : W → Free S R)
               → (∀ j → NoPure (p j)) → WF h → (∀ a → WF (k a))
               → WF (op (i₁ (catch p h k)))



    {-# TERMINATING #-}
    np-bind : ∀ {R Z : Set₁} (g : Z → Continuation) (f₁ f₂ : R → Free S Z) {q : Free S R}
            → NoPure q → fold g algE (q >>= f₁) ≡ fold g algE (q >>= f₂)
    np-bind g f₁ f₂ np-throw = refl
    np-bind g f₁ f₂ (np-end j y) = refl
    np-bind g f₁ f₂ (np-op x nx) =
      funext (λ hd →
        trans (fold-op₂ g f₁ x hd)
        (trans (cong αD (all-cong NoPure
                          (λ a → fold g algE (a >>= f₁) hd)
                          (λ a → fold g algE (a >>= f₂) hd)
                          x nx
                          (λ a na → cong (λ (F : Continuation) → F hd) (np-bind g f₁ f₂ na))))
               (sym (fold-op₂ g f₂ x hd))))
    np-bind g f₁ f₂ (np-catch b h k nb nh nk) =
      cong₃ (λ B Hh K → λ hd → B (λ x → K x hd) (Hh hd))
            (funext (λ j → np-bind g f₁ f₂ (nb j)))
            (np-bind g f₁ f₂ nh)
            (funext (λ a → np-bind g f₁ f₂ (nk a)))

    {-# TERMINATING #-}
    main : ∀ (ρ : Y → Continuation) (k : X → Free S Y) {p : Free S (Lift (suc zero) X)} → WF p → ∀ hd
         → fold ρ algE (p >>= λ { (lift x) → op (i₁ (end (λ a → fold ρ algE (k a) hd) x)) }) hd
           ≡ fold ρ algE (p >>= λ { (lift x) → k x }) hd
    main ρ k (wf-pure (lift y)) hd = refl
    main ρ k wf-throw          hd = refl
    main ρ k (wf-end j y)      hd = refl
    main ρ k (wf-op x wx)      hd =
      trans (fold-op₂ ρ f₁ x hd)
      (trans (cong αD (all-cong WF
                        (λ a → fold ρ algE (a >>= f₁) hd)
                        (λ a → fold ρ algE (a >>= f₂) hd)
                        x wx
                        (λ a wa → main ρ k wa hd)))
             (sym (fold-op₂ ρ f₂ x hd)))
      where
        f₁ : Lift (suc zero) X → Free S Y
        f₁ (lift x') = op (i₁ (end (λ a → fold ρ algE (k a) hd) x'))
        f₂ : Lift (suc zero) X → Free S Y
        f₂ (lift x') = k x'
    main ρ k (wf-catch b h' k'' nb wh wk) hd =
      cong₃ (λ B Jv Hv → B Jv Hv)
            (funext (λ j → np-bind ρ
                (λ { (lift x) → op (i₁ (end (λ a → fold ρ algE (k a) hd) x)) })
                (λ { (lift x) → k x })
                (nb j)))
            (funext (λ a → main ρ k (wk a) hd))
            (main ρ k wh hd)

    record WFTerm : Set₁ where
      constructor wft
      field
        term : Free S (Lift (suc zero) X)
        wf   : WF term

    -- catch (λ j → p >>= end j) throw k ≡ p >>= k    (p veldannet)
    catch-bind : Equation S (WFTerm × (X → Free S Y)) Y
    catch-bind = (λ{ (wft p _ , k) → op (i₁ (catch {A = X}
                                                (λ j → p >>= λ {(lift x) → op (i₁ (end j x)) })
                                                (op (i₁ throw))
                                                k)) })
                 ≐ (λ{ (wft p _ , k) → p >>= λ { (lift x) → k x} })

    catch-bind-ok : respects {C = Continuation} algE catch-bind
    catch-bind-ok ρ (wft p wf , k) = funext (λ hd → main ρ k wf hd)

  ----------------------------------------------------------------------
  -- Interaktionslove: catch-op, throw-op og end-op for en vilkårlig operation o

  module Inter (B : Set) 
              (o : ∀ {K : Set₁} → (B → K) → Σ K) 
              (nat : Natural B o)
              (X : Set) (Y V : Set₁) where

    open Op B o nat

    data MVar : Set₁ where
      hv : MVar
      kv : X → MVar
      mv : J X → B → MVar

    -- catch (λ j → o (λ b → m j b)) h k ≡ o (λ b → catch (λ j → m j b) h k)
    catch-op : Equation S ⊤ MVar
    catch-op = (λ _ → op (i₁ (catch {A = X}
                                 (λ j → op (i₂ (o (λ b → pure (mv j b)))))
                                 (pure hv)
                                 (λ a → pure (kv a)))))
               ≐ (λ _ → op (i₂ (o (λ b → op (i₁ (catch {A = X}
                                                   (λ j → pure (mv j b))
                                                   (pure hv)
                                                   (λ a → pure (kv a))))))))

    catch-op-ok : respects {C = Continuation} algE catch-op
    catch-op-ok ρ tt = funext (λ hd →
      trans (fold-o ρ (λ b → pure (mv (λ x → ρ (kv x) hd) b)) (ρ hv hd))
            (sym (fold-o ρ (λ b → op (i₁ (catch {A = X}
                                            (λ j → pure (mv j b))
                                            (pure hv)
                                            (λ a → pure (kv a))))) hd)))

    -- throw >>= (λ _ → o f) ≡ throw
    throw-op : Equation S (B → Free S V) V
    throw-op = (λ f → (op (i₁ throw)) >>= λ (_ : Y) → op (i₂ (o f))) ≐ λ f → op (i₁ throw)

    throw-op-ok : respects {C = Continuation} algE throw-op
    throw-op-ok ρ f = refl

    -- end j x >>= (λ _ → o f) ≡ end j x
    end-op : Equation S (J X × X × (B → Free S V)) V
    end-op = (λ{ (j , x , f) → (op (i₁ (end j x))) >>= λ (_ : Y) → op (i₂ (o f)) })
             ≐ (λ{ (j , x , f) → op (i₁ (end j x)) })

    end-op-ok : respects {C = Continuation} algE end-op
    end-op-ok ρ (j , x , f) = refl

  ----------------------------------------------------------------------
  -- Tensor: to operationer o₁, o₂ kommuterer, hvis algebraen gør (commD)

  module Comm (B₁ B₂ : Set)
              (o₁ : ∀ {K : Set₁} → (B₁ → K) → Σ K) (n₁ : Natural B₁ o₁)
              (o₂ : ∀ {K : Set₁} → (B₂ → K) → Σ K) (n₂ : Natural B₂ o₂)
              (commD : ∀ (u : B₁ → B₂ → D)
                     → αD (o₁ (λ a₁ → αD (o₂ (λ a₂ → u a₁ a₂))))
                     ≡ αD (o₂ (λ a₂ → αD (o₁ (λ a₁ → u a₁ a₂))))) where

    open Op B₁ o₁ n₁ renaming (fold-o to fold-o₁)
    open Op B₂ o₂ n₂ renaming (fold-o to fold-o₂)

    data KVar : Set₁ where
      kk : B₁ → B₂ → KVar

    -- o₁ (λ a₁ → o₂ (λ a₂ → k a₁ a₂)) ≡ o₂ (λ a₂ → o₁ (λ a₁ → k a₁ a₂))
    comm : Equation S ⊤ KVar
    comm = (λ _ → op (i₂ (o₁ (λ a₁ → op (i₂ (o₂ (λ a₂ → pure (kk a₁ a₂))))))))
           ≐ (λ _ → op (i₂ (o₂ (λ a₂ → op (i₂ (o₁ (λ a₁ → pure (kk a₁ a₂))))))))

    comm-ok : respects {C = Continuation} algE comm
    comm-ok ρ tt = funext (λ hd →
      trans (fold-o₁ ρ (λ a₁ → op (i₂ (o₂ (λ a₂ → pure (kk a₁ a₂))))) hd)
      (trans (cong (λ u → αD (o₁ u))
                   (funext (λ a₁ → fold-o₂ ρ (λ a₂ → pure (kk a₁ a₂)) hd)))
      (trans (commD (λ a₁ a₂ → ρ (kk a₁ a₂) hd))
      (trans (cong (λ u → αD (o₂ u))
                   (funext (λ a₂ → sym (fold-o₁ ρ (λ a₁ → pure (kk a₁ a₂)) hd))))
             (sym (fold-o₂ ρ (λ a₂ → op (i₂ (o₁ (λ a₁ → pure (kk a₁ a₂))))) hd))))))

------------- test

-- module Tests where

--   data Fire (K : Set₁) : Set₁ where
--     fire : K → Fire K

--   instance
--     fFire : Functor Fire
--     fFire = record { fmap = λ where f (fire k) → fire (f k) }



--   J₀ = JΣ Fire ⊤₁
--   S₀ = Exc J₀ + Fire
--   T  = Free S₀ ⊤₁
--   ResultTree = Free Fire (Maybe ⊤₁)

--   run : T → ResultTree
--   run = hexc' {Σ = Fire} {A = ⊤₁}

--   throw' : T
--   throw' = op (i₁ throw)

--   fire' : T → T
--   fire' m = op (i₂ (fire m))

--   end' : J₀ ⊤ → T
--   end' j = op (i₁ (end j tt))

--   catch' : (J₀ ⊤ → T) → T → (⊤ → T) → T
--   catch' p h k = op (i₁ (catch {A = ⊤} p h k))

--   ok : ResultTree
--   ok = pure (just tt₁)

--   fail : ResultTree
--   fail = pure nothing

--   fired : ResultTree → ResultTree
--   fired r = op (fire r)

--   t-pure : run (pure tt₁) ≡ ok
--   t-pure = refl

--   t-throw : run throw' ≡ fail
--   t-throw = refl

--   t-fire : run (fire' (pure tt₁)) ≡ fired ok
--   t-fire = refl

--   t-fire-throw : run (fire' throw') ≡ fired fail
--   t-fire-throw = refl

--   t-catch-end : run (catch' (λ j → end' j) (fire' (pure tt₁)) (λ _ → pure tt₁)) ≡ ok
--   t-catch-end = refl

--   t-catch-throw : run (catch' (λ j → throw') (fire' (pure tt₁)) (λ _ → pure tt₁)) ≡ fired ok
--   t-catch-throw = refl

--   t-k-fejler-ikke-h : run (catch' (λ j → end' j) (fire' (pure tt₁)) (λ _ → throw')) ≡ fail
--   t-k-fejler-ikke-h = refl

--   t-p-fejler-h : run (catch' (λ j → throw') (fire' (pure tt₁)) (λ _ → throw')) ≡ fired ok
--   t-p-fejler-h = refl

--   t-end-bind : run (catch' (λ j → end' j >>= λ _ → fire' (pure tt₁)) (pure tt₁) (λ _ → pure tt₁)) ≡ ok
--   t-end-bind = refl

--   t-throw-bind : run (throw' >>= λ _ → fire' (pure tt₁)) ≡ fail
--   t-throw-bind = refl

--   lhs-catch-bind : T → (⊤ → T) → T
--   lhs-catch-bind m k = catch' (λ j → m >>= λ _ → end' j) throw' k

--   rhs-catch-bind : T → (⊤ → T) → T
--   rhs-catch-bind m k = m >>= λ _ → k tt

--   m-fire : T
--   m-fire = catch' (λ j → throw') (fire' (pure tt₁)) (λ _ → pure tt₁)

--   m-end : T
--   m-end = catch' (λ j → end' j) (fire' (pure tt₁)) (λ _ → pure tt₁)

--   t-catch-bind-A : run (lhs-catch-bind (pure tt₁) (λ _ → throw')) ≡ fail
--   t-catch-bind-A = refl
--   t-catch-bind-A' : run (rhs-catch-bind (pure tt₁) (λ _ → throw')) ≡ fail
--   t-catch-bind-A' = refl

--   t-catch-bind-B : run (lhs-catch-bind throw' (λ _ → fire' (pure tt₁))) ≡ fail
--   t-catch-bind-B = refl
--   t-catch-bind-B' : run (rhs-catch-bind throw' (λ _ → fire' (pure tt₁))) ≡ fail
--   t-catch-bind-B' = refl

--   t-catch-bind-C : run (lhs-catch-bind m-fire (λ _ → throw')) ≡ fired fail
--   t-catch-bind-C = refl
--   t-catch-bind-C' : run (rhs-catch-bind m-fire (λ _ → throw')) ≡ fired fail
--   t-catch-bind-C' = refl

--   t-catch-bind-D : run (lhs-catch-bind m-fire (λ _ → fire' (pure tt₁))) ≡ fired (fired ok)
--   t-catch-bind-D = refl
--   t-catch-bind-D' : run (rhs-catch-bind m-fire (λ _ → fire' (pure tt₁))) ≡ fired (fired ok)
--   t-catch-bind-D' = refl

--   t-catch-bind-E : run (lhs-catch-bind m-end (λ _ → throw')) ≡ fail
--   t-catch-bind-E = refl
--   t-catch-bind-E' : run (rhs-catch-bind m-end (λ _ → throw')) ≡ fail
--   t-catch-bind-E' = refl

--   t-catch-bind-C= : run (lhs-catch-bind m-fire (λ _ → throw')) ≡ run (rhs-catch-bind m-fire (λ _ → throw'))
--   t-catch-bind-C= = refl

--   m-pure : T
--   m-pure = catch' (λ j → pure tt₁) (fire' (pure tt₁)) (λ _ → pure tt₁)

--   t-catch-bind-bad-lhs : run (lhs-catch-bind m-pure (λ _ → throw')) ≡ fail
--   t-catch-bind-bad-lhs = refl

--   t-catch-bind-bad-rhs : run (rhs-catch-bind m-pure (λ _ → throw')) ≡ fired fail
--   t-catch-bind-bad-rhs = refl