import IPRADerivations.Core.Chain
import IPRADerivations.Combinatorics.RepeatedSupport
import IPRADerivations.Foundations.IntervalAdditive
import IPRADerivations.Foundations.WeightedFibers

/-! # Comparing weighted counts by matching repeated choices

A choice on the left has s labels and a choice on the right has t labels.
The two families may use different bounds and read different data.
Only active choices need to be matched. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Combinatorics.RepeatedSupport

open_ipra exports
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.PairedSum (fstB sndB)
open LeanProofs.IPRA.Combinatorics.FiniteBijection (mapsAll retAll' subst_mapsAll subst_retAll' finite_bijection)
open LeanProofs.IPRA.Foundations.NaturalHistogram (fiber fiber_sum routed routed_at)
open LeanProofs.IPRA.Foundations.IntervalAdditive (sg_of_le_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G f g a b : PTm 2} {s t N M x y z i : PTm n}

def matchData (N M x y : PTm n) := pairT (pairT N x) (pairT M y)

def matching (F G f g : PTm 2) (s t N M x y : PTm n) :=
  let p := fstB (copies f)
  let q := sndB (copies g)
  let z := matchData N M x y
  mapsAll F p q (s*N) (t*M) z ⋏ mapsAll G q p (t*M) (s*N) z ⋏
    retAll' F G p (s*N) z ⋏ retAll' G F q (t*M) z

ipra_subst matchData
ipra_subst matching [subst_mapsAll,subst_retAll',subst_matchData]

theorem matching_sum (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] matching F G f g s t N M x y) :
    Γ ⊢[PRAAx] ap2 (sumF (sg f)) N x * s ≐ ap2 (sumF (sg g)) M y * t := by
  have e := finite_bijection _ _ _ _ h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂
  exact ipra_chain [← copies_sum f s x hN, ← fst_sum _ _ _ (pairT M y), e,
    snd_sum _ _ (pairT N x) _, copies_sum g t y hM]

def bits (a : PTm 2) (N z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ le (inst2 a (var 0) (Syn.shift z)) one)

ipra_subst bits [Syn.shift_subst,Syn.subst_shift,subst_inst2]

theorem bits_at (h : Γ ⊢[PRAAx] bits a N z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (inst2 a i z) one := by
  ipra_elim h at i with [hi] using [bits,subst_inst2]

theorem active_fiber (f : PTm 2) (x i : PTm n) (h : Γ ⊢[PRAAx] bits a N z) :
    Γ ⊢[PRAAx] ap2 (sumF (sg (rowB (routed a f)))) N (pairT i (pairT z x)) ≐
      fiber a f N z x i := by
  refine Prf.eqTrans (sum_congr_bounded _ _ _ _ _ ?_) (fiber_sum _ _ _ _ _ _).eqSymm
  ipra_enter [hj] with [h] using [subst_bits]
  rw [FiniteBijection.inst2_sgB]
  apply sg_of_le_one
  exact le_congr ((Fubini.row_pt _ _ _ _).eqTrans (routed_at _ _ _ _ _ _)).eqSymm (one_mul one)
    (Common.mul_le_mul (Common.eqb_le_one _ _) (bits_at h hj))

theorem matching_fibers {w j : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M)
    (ha : Γ ⊢[PRAAx] bits a N z) (hb : Γ ⊢[PRAAx] bits b M w)
    (h : Γ ⊢[PRAAx] matching F G (rowB (routed a f)) (rowB (routed b g)) s t N M
      (pairT i (pairT z x)) (pairT j (pairT w y))) :
    Γ ⊢[PRAAx] fiber a f N z x i * s ≐ fiber b g M w y j * t :=
  ipra_chain [congrMul (active_fiber f x i ha).eqSymm (.eqRefl s), matching_sum hN hM h,
    congrMul (active_fiber g y j hb) (.eqRefl t)]

#print axioms matching_sum
#print axioms bits_at
#print axioms active_fiber
#print axioms matching_fibers

end LeanProofs.IPRA.Combinatorics.RepeatedSupport
