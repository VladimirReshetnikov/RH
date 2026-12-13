import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityRadius

/-! A computable mask for the parity rectangle viewed on the two original signed Jacobi indices. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityMask

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient subst_quotient subst_remainder)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat zabs_tri zabs_neg zabs_scale zabs_congr subst_zabs)
open TerminalVacuumJacobiIndex (mode stepIndex subst_mode)
open TerminalVacuumJacobiSigmaParityInverse (first second)
open TerminalVacuumJacobiSigmaParityBounds (plus add_both inside outside)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open GaussianRationalHorner (qzero)
open TerminalVacuumJacobiSigmaParityRadius (inBox subst_first subst_second radius width core support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def excess (L : PTm n) (i j : ZT n) :=
  monus (zabs (first i j)) L + monus (zabs (second i j)) L

def mask (L : PTm n) (i j : ZT n) (z : PTm n) :=
  let u := sg (excess L i j)
  monus one u*z + u*qzero

ipra_subst excess [subst_zabs,subst_first,subst_second]
ipra_subst mask [sg, GaussianRationalHorner.subst_qzero]

theorem fits (L : PTm n) (i j : ZT n) (h : Γ ⊢[PRAAx] inBox L i j) :
    Γ ⊢[PRAAx] excess L i j ≐ zero :=
  (congrAdd h.andE₁ h.andE₂).eqTrans (zero_add zero)

theorem fits_of_zero (L : PTm n) (i j : ZT n) (h : Γ ⊢[PRAAx] excess L i j ≐ zero) :
    Γ ⊢[PRAAx] inBox L i j := by
  let x := monus (zabs (first i j)) L
  let y := monus (zabs (second i j)) L
  exact .andI (le_antisymm (le_congr (.eqRefl _) h (le_add_right x y)) (zero_le _))
    (le_antisymm (le_congr (.eqRefl _) h (le_add_left y x)) (zero_le _))

theorem keep (L : PTm n) (i j : ZT n) (z : PTm n) (h : Γ ⊢[PRAAx] inBox L i j) :
    Γ ⊢[PRAAx] mask L i j z ≐ z := by
  have e := (Common.congrSg (fits _ _ _ h)).eqTrans sg_zero
  exact (congrAdd (congrMul ((congrMonus (.eqRefl one) e).eqTrans (monus_zero _)) (.eqRefl z))
    (congrMul e (.eqRefl qzero))).eqTrans (by ipra_ring)

theorem remove_term (L : PTm n) (i j : ZT n) (z : PTm n)
    (h : Γ ⊢[PRAAx] excess L i j ≐ succ (pred (excess L i j))) :
    Γ ⊢[PRAAx] mask L i j z ≐ qzero := by
  have e := (Common.congrSg h).eqTrans (sg_succ _)
  exact (congrAdd (congrMul ((congrMonus (.eqRefl one) e).eqTrans (monus_self _)) (.eqRefl z))
    (congrMul e (.eqRefl qzero))).eqTrans (by ipra_ring)

theorem clipped (left right : Bool) (N L j k z : PTm n) (b s : ZT n)
    (h : Γ ⊢[PRAAx] le (width N L b s) j ⋎ le (width N L b s) k) :
    Γ ⊢[PRAAx] mask L (mode left N b j) (mode right N s k) z ≐ qzero := by
  let i := mode left N b j
  let t := mode right N s k
  refine .orE (zero_or_succ (excess L i t)) ?_ (remove_term L i t z Prf.hyp0)
  ipra_branch hit with [h]
  have fit := support left right N L j k b s (fits_of_zero L i t hit)
  exact .orE h (lt_irrefl j _ (le_trans fit.andE₁.wk Prf.hyp0))
    (lt_irrefl k _ (le_trans fit.andE₂.wk Prf.hyp0))

#print axioms fits
#print axioms fits_of_zero
#print axioms keep
#print axioms remove_term
#print axioms clipped

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityMask
