import IPRADerivations.Algebra.FiniteSeries.MonicMatrixProjection
import IPRADerivations.Algebra.FiniteSeries.ProjectedTable
import IPRADerivations.Algebra.FiniteSeries.QuadraticFrobeniusForms
import IPRADerivations.Algebra.FiniteSeries.MapTaylor
import IPRADerivations.Algebra.FiniteSeries.MatrixTaylorOrder
import IPRADerivations.Algebra.FiniteSeries.GapFamily

/-! # Read an entire matrix of Taylor corrections over the residue algebra

Project the coefficients and the matrix independently. The projected
Taylor program then agrees in every row with the same family of odd
gaps. Keep the full coefficient width throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt subst_residueRelation)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def extendedRows (π u : PTm 2) (p F P T d L E Λ r M H y v : PTm n) :=
  let N := wordLength d L
  let w := FiniteSeries.familyData p F P T N L M (variableTable p F d L) E Λ r d
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    jetMap π (Syn.shift N) (Syn.shift y) (inst2 u (var 0) (Syn.shift v)) ≐
      inst2 formSeriesBody (var 0) (Syn.shift w))

namespace MonicCoefficients

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

theorem full_correction (f : PTm 2) (q p F R S t d L P M h x C X T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (cut : Γ ⊢[PRAAx] lt d (pw p T))
    (row : Γ ⊢[PRAAx] residueRow p F L P M h)
    (coeff : Γ ⊢[PRAAx] projectedTable f p F d x (inertSeries p F (residueRelation q p F R) t d C X)) :
    let r := residueRelation q p F R
    let N := wordLength d L
    Γ ⊢[PRAAx] projectJet p F N
      (taylorAt f q F R S N (succ d) (networkForm q F R S d L P h) x) ≐
        gapSeries p F r t N (networkForm p F r t d L M h)
          (positiveGaps two T) (inertTable p F r t T C X) T d := by
  intro r N
  have hom := PackedMonicCoefficients.full_hom q p F R S t hq hp.andE₁ hd hF hR
  have hr := residue_relation_lt q p F R (le_trans Common.one_le_two hp.andE₁)
  have form := full_form q p F R S t d L P M h hq hp.andE₁ hd hF hR row
  have data := inert_form_computed p F r t d L M h C X hp hF hr
  refine Prf.eqTrans ?_ (inert_form_gaps p F r t d L M h C X _ _ T hp hF hr cut data)
  refine Prf.eqTrans ?_ (eval_jet_congr _ _ _ _ _ _ form (.eqRefl _))
  refine jet_map_taylor projectBody f _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom ?_
  ipra_enter [hi] using [subst_inst2,subst_entry]
  have read := coeff.allOpen.wk.impE hi
  simp only [Syn.shift,subst_inertSeries] at read
  exact (project_body _ _ _).eqTrans read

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

#print axioms full_correction
#print axioms full_rows

end MonicCoefficients
end LeanProofs.IPRA.Algebra.FiniteSeries
