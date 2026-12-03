import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FerrersCuts
inductive Mode where | A | P | B deriving DecidableEq, Repr
open Mode

def pick (mode : Mode) (s g b : ℤ) : ℤ :=
  match mode with | A => s | P => g | B => b

abbrev pos (t : ℤ) := max t 0

structure Cover where
  i : ℤ
  j : ℤ
  k : ℤ
  l : ℤ
  n : ℤ
  o : ℤ

def Cover.allowed (R : Cover) (a b c u v w : ℤ) : Prop :=
  0 ≤ R.i ∧ R.i ≤ a ∧ 0 ≤ R.j ∧ R.j ≤ b ∧ 0 ≤ R.k ∧ R.k ≤ c ∧
  0 ≤ R.l ∧ R.l ≤ u ∧ 0 ≤ R.n ∧ R.n ≤ v ∧ 0 ≤ R.o ∧ R.o ≤ w

def Cover.size (R : Cover) := R.i + R.j + R.k + R.l + R.n + R.o

def Cover.area (R : Cover) (a b c u v w : ℤ) :=
  (a-R.i)*((u-R.l)+(v-R.n)+(w-R.o)) + (b-R.j)*((u-R.l)+(v-R.n)) +
  (c-R.k)*(u-R.l)

def loss (z t f : Mode) (a b c u v w q : ℤ) :=
  let m := min b v
  let missing := pick t (pos (q-u)) (pos (q-u-v)) 0 +
                 pick f (pos (q-a-m)) (pos (q-a-m-c)) 0
  let capacity := pick z 0 (pos (a-w)) a + pick t 0 v (v+w) +
                  pick f 0 (min (q-a) c) (q-a)
  max missing (q-capacity)

def budget (z t f : Mode) (a b c u v w : ℤ) :=
  pick z (a*u) (if a<w then a*u else w*(u+v+w-a)) 0 +
  pick t (a*(v+w)+b*v) (a*w) 0 + pick f ((b+c)*u) (b*u) 0

structure RankData {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ) : Prop where
  card : (N:ℤ) = u+v+w
  freq : ∀ i, a ≤ q i ∧ q i ≤ a+b+c ∧ q i ≤ a+u+min b v
  cover : ∀ R : Cover, R.allowed a b c u v w →
    ∑ i, pos (q i-R.size) ≤ R.area a b c u v w

theorem byCovers {N : ℕ} {q : Fin N → ℤ} {a b c u v w : ℤ}
    (hd : RankData q a b c u v w) (z t f : Mode) (e : ℤ) (R S : Cover)
    (hr : R.allowed a b c u v w) (hs : S.allowed a b c u v w)
    (hf : ∀ n : ℤ, a ≤ n → n ≤ a+b+c → n ≤ a+u+min b v →
      loss z t f a b c u v w n ≤ e+pos (n-R.size)+pos (n-S.size))
    (hb : (u+v+w)*e + R.area a b c u v w + S.area a b c u v w ≤ budget z t f a b c u v w) :
    ∑ i, loss z t f a b c u v w (q i) ≤ budget z t f a b c u v w := by
  have hp := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun i _ =>
    hf (q i) (hd.freq i).1 (hd.freq i).2.1 (hd.freq i).2.2)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hd.card] at hp
  linarith only [hp, hd.cover R hr, hd.cover S hs, hb]

end FerrersCuts
