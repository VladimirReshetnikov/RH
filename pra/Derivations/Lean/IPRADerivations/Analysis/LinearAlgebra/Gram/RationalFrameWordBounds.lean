import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameWords

/-! # Size bounds for the six computed colors

The residue codes use remainders, so their size bounds apply even to
unrestricted entries. The rank itself is bounded by the frame length. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 10800

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Foundations.ResidueWords (code code_lt same_digit same_rem subst_code)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open FrameColors (args subst_args mask mask_at radius subst_radius)

namespace FrameWords

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameWords} {K : PTm 2}
variable {G N i k x b n j f : PTm q}

theorem index_pos (n f : PTm q) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (index b n f) := pw_one_le hb _

theorem volume (b n f : PTm q) (a c : ℕ) (h : c = a*2) (k : ℕ) :
    Γ ⊢[PRAAx] pw (pw b (num a * pw n (num k))) (two*f*(n*n)) ≐
      pw b (num c * pw n (num (k+2)) * f) := by
  subst c
  have e : Γ ⊢[PRAAx] pw n (num (k+2)) ≐ pw n (num k)*n*n :=
    (pw_succ n (num (k+1))).eqTrans (congrMul (pw_succ n (num k)) (.eqRefl _))
  refine (pw_pow _ _ _).eqTrans (congrAp2 powF ?_ (.eqRefl _))
  ipra_rw [e,← PowerTactics.pt_num_mul a 2]
  change Γ ⊢[PRAAx] num a * pw n (num k) * (two*f*(n*n)) ≐
    num a * two * (pw n (num k)*n*n) * f
  ipra_ring

theorem fits (j : PTm q) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (hf : Γ ⊢[PRAAx] le one f) (hn : Γ ⊢[PRAAx] le n b)
    (hi : Γ ⊢[PRAAx] le (inst2 C.cellRank i x) n) :
    Γ ⊢[PRAAx] C.colors.fits i (args x b n j f) b n j f := by
  have pos : Γ ⊢[PRAAx] le one b := le_trans (by ipra_le!) hb
  have base := index_pos n f pos
  have p : Γ ⊢[PRAAx] pw (pw b (num 135*n)) (two*f*(n*n)) ≐
      pw b (num 270 * pw n (num 3) * f) := by
    have e := volume (Γ := Γ) b n f 135 270 rfl 1
    ipra_rw [Common.pw_one] at e
    exact e
  have s := volume (Γ := Γ) b n f 183 366 rfl 2
  have r : Γ ⊢[PRAAx] pw (pw (index b n f) j) n ≐ pw (index b n f) (j*n) := pw_pow _ _ _
  unfold FrameColors.fits
  refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ ?_))))
  · exact lt_congr (rank_at C i x b n j f).eqSymm (.eqRefl _) (FrameColors.cell_bound hb hf hn hi)
  · exact lt_congr (products_at C i x b n j f).eqSymm p
      (series_lt C.products (n*n) (pairT i x) (two*f) (pw_one_le pos (num 135*n)))
  · exact lt_congr (lift_at C i x b n j f).eqSymm (.eqRefl _) (code_lt _ _ _ base)
  · exact lt_congr (residue_at C i x b n j f).eqSymm r
      (code_lt C.residue n (pairT i x) (pw_one_le base j))
  · exact lt_congr (short_at C i x b n j f).eqSymm s
      (series_lt C.shared (n*n) (pairT i x) (two*f) (pw_one_le pos (num 183*pw n two)))
  · exact lt_congr (isotropic_at C i x b n j f).eqSymm (.eqRefl _) (code_lt _ _ _ base)

def ranks (C : FrameWords) (K : PTm 2) (N x n : PTm q) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    le (inst2 C.cellRank (var 0) (Syn.shift x)) (Syn.shift n))

ipra_subst ranks [Syn.subst_shift,Syn.shift_subst]

theorem valid (j : PTm q) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (hf : Γ ⊢[PRAAx] le one f) (hn : Γ ⊢[PRAAx] le n b)
    (ok : Γ ⊢[PRAAx] C.ranks K N x n) :
    Γ ⊢[PRAAx] C.colors.valid (mask K) N (args x b n j f) b n j f := by
  unfold FrameColors.valid
  ipra_enter [hi,on] with [hb,hf,hn] using [FrameColors.subst_fits,subst_args]
  ipra_rw [mask_at] at on
  exact fits _ hb hf hn ((ok.allOpen.wk.wk.impE hi).impE on)

#print axioms fits
#print axioms valid

end FrameWords
end LeanProofs.IPRA.Analysis.RationalLatticeBox
