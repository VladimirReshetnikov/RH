import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxDualSupport
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxWordData

/-! # Constructing the integral presentation of an accepted word

The first recovered column is the signed quotient determined by
the congruences. The second is the original coefficient of the
quadratic generator in the integral basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1860000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra


open LeanProofs.IPRA.Combinatorics.SignedBoxGrid
  (readColumn readArgs subst_readArgs recoverColumn)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem change_entries {A B a b c e f : ZT n}
    (ha : Γ ⊢[PRAAx] ZT.eq A a) (hb : Γ ⊢[PRAAx] ZT.eq B b)
    (hc : Γ ⊢[PRAAx] ZT.eq A (ZT.ofNat two * c + B))
    (he : Γ ⊢[PRAAx] ZT.eq e c) (hf : Γ ⊢[PRAAx] ZT.eq f B) :
    Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat two * e + ZT.ofNat one * f) ⋏ ZT.eq b f := by
  refine .andI ?_ (ZT.eq_trans (ZT.eq_symm hb) (ZT.eq_symm hf))
  ipra_zlc hc - ha - 2 * he - hf

theorem word_entries (L N P r s w j i : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] le one (accepts L N P r s w))
    (hj : Γ ⊢[PRAAx] lt j L) (hi : Γ ⊢[PRAAx] lt i N) :
    let q := wordData L N P r s w
    let x := readArgs L N q j
    Γ ⊢[PRAAx] ZT.eq ((readColumn rawWord false).val i x)
        (ZT.ofNat two * integralA.val i (pairT j q) + ZT.ofNat one * integralB.val i (pairT j q)) ⋏
      ZT.eq ((readColumn rawWord true).val i x) (integralB.val i (pairT j q)) := by
  have e := word_represents (Γ := Γ) L N P r s w
  have cols (side : Bool) := ZB.sameOn_at (recoverColumn rawWord side L N _ s w j e hj) hi
  exact change_entries (cols false) (cols true) (coefficients L N P r s w j i hp h hj hi)
    (integralA_at L N P r s w j i) (integralB_at L N P r s w j i)

theorem word_presents (L N P r s w j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] le one (accepts L N P r s w))
    (hj : Γ ⊢[PRAAx] lt j L) :
    let q := wordData L N P r s w
    Γ ⊢[PRAAx] presents rawWord integralA integralB L N q j (pairT j q) := by
  dsimp only [presents,ZB.combination,ZB.sameOn]
  refine .andI ?_ ?_
  · ipra_enter [hi] with [hj,hp,h] using [subst_readArgs,subst_wordData,subst_accepts,ZT.subst_ofNat,two]
    exact (word_entries _ _ _ _ _ _ _ _ hp h hj hi).andE₁
  · ipra_enter [hi] with [hj,hp,h] using [subst_readArgs,subst_wordData,subst_accepts]
    exact (word_entries _ _ _ _ _ _ _ _ hp h hj hi).andE₂

theorem word_layout (L N P r s w : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] le one (accepts L N P r s w)) :
    Γ ⊢[PRAAx] layout rawWord integralA integralB L N (wordData L N P r s w) := by
  unfold layout
  ipra_enter [hj] with [hp,h] using [subst_wordData,subst_accepts]
  exact word_presents _ _ _ _ _ _ _ hp h hj

theorem word_lattice (L N T P k s w : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k))
    (h : Γ ⊢[PRAAx] le one (accepts L N P (root T k) s w)) :
    Γ ⊢[PRAAx] lattice integralA integralB L N T P k (wordData L N P (root T k) s w) :=
  lattice_of_admissible rawWord integralA integralB L N T P k _ hp hd
    (word_layout L N P _ s w hp h)
    (admissible_of_accepts rawWord L N P _ _ s w hp (word_represents _ _ _ _ _ _) h)

#print axioms word_entries
#print axioms word_presents
#print axioms word_layout
#print axioms word_lattice

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
