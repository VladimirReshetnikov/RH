import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFullCorrection
import IPRADerivations.Algebra.FiniteSeries.MatrixTaylorOrder

/-! # One lifted Taylor program supplies the entire family of reduced rows

The program uses the same coefficient generator and lifted matrix
at every row. The coefficient and matrix checks are independent. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residueMatrix (p F H L P M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    residueRow (Syn.shift p) (Syn.shift F) (Syn.shift L) (Syn.shift P) (Syn.shift M) (var 0))
ipra_subst residueMatrix [Syn.subst_shift,Syn.shift_subst,subst_residueRow]

theorem full_rows (f : PTm 2) (q p F R S t d L P M H x C X T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (cut : Γ ⊢[PRAAx] lt d (pw p T))
    (rows : Γ ⊢[PRAAx] residueMatrix p F H L P M)
    (coeff : Γ ⊢[PRAAx] projectedTable f p F d x (inertSeries p F (residueRelation q p F R) t d C X)) :
    let r := residueRelation q p F R
    Γ ⊢[PRAAx] extendedRows projectBody (matrixTaylorBody f) p F r t d L (positiveGaps two T)
      (inertTable p F r t T C X) T M H (pairT p F) (tripleData q F R S d L P x) := by
  intro r
  unfold extendedRows r
  ipra_enter [hi] with [hq,hp,hd,hF,hR,cut,coeff] using [subst_prime,dvd,pw,subst_jetMap,
    subst_inst2,subst_wordLength,subst_tripleData,subst_projectedTable,subst_inertSeries,
    subst_residueRelation,FiniteSeries.subst_familyData,subst_variableTable,subst_positiveGaps,
    subst_inertTable]
  refine (jet_map_congr projectBody _ _ (matrix_taylor_body_at f _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (form_series_at _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
  exact full_correction f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hp hd hF hR cut
    (rows.allOpen.wk.impE hi) coeff

#print axioms full_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
