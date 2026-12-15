import IPRADerivations.Algebra.DividedPowers.LogCorrectionRows
import IPRADerivations.Algebra.DividedPowers.TranslatedSlopeRows
import IPRADerivations.Algebra.FiniteSeries.MatrixPrograms
import IPRADerivations.Algebra.FiniteSeries.ProjectedTable

/-! # The univariate correction program at an arbitrary parameter

Pack the logarithm and curve data once, independently of the row.
The order test is unbounded in the truncation parameter. The exact
slope equations and projection hold through the requested order. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (subst_scalarVector)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree subst_inertDegree)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def logCode (q p F R S X V y H : PTm n) :=
  pairT (pairT (pairT q p) (pairT F R)) (pairT (pairT S X) (pairT V (pairT y H)))
omit [Coefficients] in
ipra_subst logCode

def logProgram : PTm 2 :=
  let j := var 0
  let l := fstT (var 1)
  let r := sndT (var 1)
  let q := fstT (fstT l)
  let p := sndT (fstT l)
  let F := fstT (sndT l)
  let R := sndT (sndT l)
  let S := fstT (fstT r)
  let X := sndT (fstT r)
  let V := fstT (sndT r)
  let y := fstT (sndT (sndT r))
  let H := sndT (sndT (sndT r))
  logCorrection q p F R S X V y j (entry H j)

theorem log_program_at (q p F R S X V y H j : PTm n) :
    Γ ⊢[PRAAx] inst2 logProgram j (logCode q p F R S X V y H) ≐
      logCorrection q p F R S X V y j (entry H j) := by
  ipra_eval [logProgram,logCode,subst_logCorrection,subst_entry]

theorem log_program_order (q p F R S X V y H : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] correctionOrder logProgram q F (logCode q p F R S X V y H) := by
  unfold correctionOrder
  ipra_enter [hj] with [hp] using [subst_inst2,subst_logCode,subst_coeffZero]
  exact (log_program_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (log_correction_low _ _ _ _ _ _ _ _ _ _ (le_trans (le_of_lt hj) hp))

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

theorem log_correction_program (p d F R S X U V a h H A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (hq : Γ ⊢[PRAAx] le two (pw p (d+d)))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (root : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffPower q F R S X (inertDegree p) ≐ coeffScale q F p U)
    (inv : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (second : Γ ⊢[PRAAx] projectedLogSecond p (d+d) F R S X d a H)
    (proj : Γ ⊢[PRAAx] projectJet p F (succ d) H ≐ A)
    (va : Γ ⊢[PRAAx] jetVanish p F (succ d) A (succ p)) :
    let q := pw p (d+d)
    let x := logCode q p F R S X V (slopeData p (d+d) F R S d a h) H
    Γ ⊢[PRAAx] correctionOrder logProgram q F x ⋏
      slopeRows logProgram p (d+d) F R S X d a h (pred (pw p two)) x ⋏
      projectedTable logProgram p F d x A := by
  have low : Γ ⊢[PRAAx] jetVanish p F (succ d) (projectJet p F (succ d) H) (succ p) := by
    ipra_rw [proj] using [subst_jetVanish]
    exact va
  dsimp only
  refine .andI (log_program_order _ _ _ _ _ _ _ _ _ hp.andE₁) (.andI ?_ ?_)
  · unfold slopeRows slopeRowTest
    ipra_enter [hj] with [hp,h₃,hq,hF,hR,root,inv,second,low] using [subst_prime,pw,subst_inertDegree,
      subst_coeffPower,subst_coeffScale,subst_coeffMul,subst_coeffUnit,subst_projectedLogSecond,
      subst_jetVanish,subst_projectJet,subst_logCode,subst_slopeData,subst_pairT,subst_inst2]
    ipra_scope j sh Δ shifting [p,d,F,R,S,X,U,V,a,h,H]
    have row := log_correction_row p' d' F' R' S' X' U' V' a' h' H' j hp h₃ hq hF hR root inv second low hj
    exact (scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ (.eqRefl _)
      (log_program_at _ _ _ _ _ _ _ _ _ _))).eqTrans row.andE₁
  · unfold projectedTable
    ipra_enter [hj] with [hp,h₃,hq,hF,hR,root,inv,second,low,proj] using [subst_prime,pw,subst_inertDegree,
      subst_coeffPower,subst_coeffScale,subst_coeffMul,subst_coeffUnit,subst_projectedLogSecond,
      subst_jetVanish,subst_projectJet,subst_logCode,subst_slopeData,subst_scalarVector,subst_inst2,subst_entry]
    ipra_scope j sh Δ shifting [p,d,F,R,S,X,U,V,a,h,H]
    have row := (log_correction_row p' d' F' R' S' X' U' V' a' h' H' j hp h₃ hq hF hR root inv second low hj).andE₂
    rw [coordinate_scale,coordinate_scale] at row
    exact (scalar_coordinate_congr _ _ _ (log_program_at _ _ _ _ _ _ _ _ _ _)).eqTrans
      (row.eqTrans ((project_jet_at _ _ _ _ _ hj).eqSymm.eqTrans (entry_congr proj (.eqRefl j))))

#print axioms log_program_at
#print axioms log_program_order
#print axioms log_correction_program

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
