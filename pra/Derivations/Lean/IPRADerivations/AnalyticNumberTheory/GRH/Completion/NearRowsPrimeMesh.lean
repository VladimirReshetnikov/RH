import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsSlackSigned
import IPRADerivations.Core.SumTactics

/-! Price the change of harmonic mesh in the smoothed prime sum.
The same charge works at every index up to the integer cutoff,
including the zero row. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsPrimeMesh

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue twisted_residue_le_two
  smoothedBody smoothed_body_formula smoothedNumerator)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (k : PTm n) := two*succ k*succ k
def charge (k : PTm n) := num 3*k*factor k

ipra_subst factor
ipra_subst charge

private theorem quotient (a j : PTm n) : Γ ⊢[PRAAx] le (quo a j) a := by
  ipra_induct a
  · ipra_rw [quo_zero]
    exact le_refl _
  · ipra_step [ih]
    ipra_rw [quo_succ]
    exact le_congr (.eqRefl _) ((add_succ _ _).eqTrans (congrSucc (add_zero _)))
      (add_le_add₂ ih (Common.eqb_le_one _ _))

theorem cell (k j F G b X Y : PTm n)
    (hj : Γ ⊢[PRAAx] le j k) (hb : Γ ⊢[PRAAx] le b two)
    (h : Γ ⊢[PRAAx] le (charge k*(F*Y)) (charge k*(G*X)+succ j*(F*G))) :
    let w := monus (k*quo (fact k) j) (fact k)
    Γ ⊢[PRAAx] le (charge k*(F*(b*Y*w))) (charge k*(G*(b*X*w))+two*succ k*(F*G)*(k*fact k)) := by
  intro w
  have hw : Γ ⊢[PRAAx] le w (k*fact k) :=
    le_trans (Common.monus_le_self _ _) (mul_le_mul_left k (quotient _ _))
  have room := Common.mul_le_mul (Common.mul_le_mul hb (show Γ ⊢[PRAAx] le (succ j) (succ k) by ipra_le! with [hj])) hw
  ipra_le! with [mul_le_mul_left (b*w) h,mul_le_mul_left (F*G) room]

def rows (s g : SmoothingData) (k x : PTm n) : Fm PTm n :=
  let M := scalarAt s.mesh x
  let N := scalarAt g.mesh x
  let F := fact (scalarAt s.horizon x)
  let G := fact (scalarAt g.horizon x)
  .all (le (var 0) (Syn.shift k) ⟶
    le (Syn.shift (charge k)*(Syn.shift F*Lam wt (var 0) (Syn.shift (pairT N G))))
      (Syn.shift (charge k)*(Syn.shift G*Lam wt (var 0) (Syn.shift (pairT M F)))+
        succ (var 0)*Syn.shift (F*G)))

private theorem total (s g : SmoothingData) (k x J : PTm n)
    (hs : Γ ⊢[PRAAx] scalarAt s.cutoff x ≐ k) (hg : Γ ⊢[PRAAx] scalarAt g.cutoff x ≐ k)
    (hd : Γ ⊢[PRAAx] scalarAt g.twist x ≐ scalarAt s.twist x)
    (hq : Γ ⊢[PRAAx] scalarAt g.modulus x ≐ scalarAt s.modulus x)
    (hJ : Γ ⊢[PRAAx] le J (succ k)) (h : Γ ⊢[PRAAx] rows s g k x) :
    let F := fact (scalarAt s.horizon x)
    let G := fact (scalarAt g.horizon x)
    Γ ⊢[PRAAx] le (charge k*(F*ap2 (sumF (smoothedBody g)) J x))
      (charge k*(G*ap2 (sumF (smoothedBody s)) J x)+J*(two*succ k*(F*G)*(k*fact k))) := by
  dsimp only
  unfold rows at h
  ipra_sum_lin on J [hi] with [hs,hg,hd,hq,hJ] using [subst_scalarAt,fact,subst_ap2]
  ipra_scope i sh Δ shifting [k,x]
  have hj := Order.le_of_lt_succ (lt_of_lt_of_le hi hJ)
  have row := h.allOpen.wk.impE hj
  simp only [Syn.shift,subst_charge,subst_scalarAt,fact,subst_ap2,subst_pairT,PTm.subst_zero,PTm.subst_mul] at row
  rw [smoothed_body_formula,smoothed_body_formula]
  ipra_rw [hs,hg,hd,hq] using [twistedResidue,fact]
  exact cell k' i _ _ _ _ _ hj (twisted_residue_le_two _ _ _) row

theorem component (s g : SmoothingData) (k x : PTm n)
    (hs : Γ ⊢[PRAAx] scalarAt s.cutoff x ≐ k) (hg : Γ ⊢[PRAAx] scalarAt g.cutoff x ≐ k)
    (hd : Γ ⊢[PRAAx] scalarAt g.twist x ≐ scalarAt s.twist x)
    (hq : Γ ⊢[PRAAx] scalarAt g.modulus x ≐ scalarAt s.modulus x)
    (h : Γ ⊢[PRAAx] rows s g k x) :
    let F := fact (scalarAt s.horizon x)
    let G := fact (scalarAt g.horizon x)
    Γ ⊢[PRAAx] le (num 3*k*(F*smoothedNumerator g x))
      (num 3*k*(G*smoothedNumerator s x)+F*G*(k*fact k)) := by
  intro F G
  unfold smoothedNumerator
  ipra_rw [hs,hg]
  apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (factor k) by ipra_pos using [factor])
  have sum := total s g k x (succ k) hs hg hd hq (le_refl _) h
  exact le_congr (by unfold charge factor; ipra_ring) (by unfold charge factor; ipra_ring) sum

#print axioms component

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsPrimeMesh
