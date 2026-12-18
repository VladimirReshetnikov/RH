import IPRADerivations.Algebra.FiniteSeries.PackedEvalNilpotent
import IPRADerivations.Algebra.FiniteSeries.ParameterTowerHom
import IPRADerivations.Algebra.FiniteSeries.TowerResidueExact
import IPRADerivations.Algebra.FiniteSeries.EvaluationKernel
import IPRADerivations.Algebra.FiniteSeries.ResidueKernel
import IPRADerivations.Algebra.FiniteSeries.ProjectedTable
import IPRADerivations.Algebra.FiniteSeries.CoefficientMapComposition

/-! # The residue of the parameter ring inside the residue of the tower

Evaluation at the tower parameter maps the parameter ring into the tower
packet. Followed by the residue map of the tower it reads only the first `I`
coordinates modulo `p` of an element: the residue of the tower parameter is
nilpotent of order `I`, so the higher coordinates do not contribute
(`tower_residue_eval_parameter`, `tower_residue_factor_at`).

So the composite factors through the reduction of the parameter ring, followed
by evaluation at the residue of the tower parameter, which is a coefficient
homomorphism out of any packet whose generator is nilpotent of the same order
(`nilpotent_eval_hom`).

`reduced_coefficient_factor` turns this into a statement on tables: if the
reductions of the outputs of a program are the entries of a series `A`, the
residues of the composite program are the entries of the image of `A`. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable [Coefficients]

omit [Coefficients] in
/-- The residues of a composite program from the reductions of the outputs of the program, when
the residue of the second map factors through the reduction. -/
theorem reduced_coefficient_factor (g θ μ f : PTm 2) (p I d w x y z A B j : PTm n)
    (factor : Γ ⊢[PRAAx] inst2 g (inst2 θ (inst2 f j w) y) x ≐
      inst2 μ (scalarVector p I one (inst2 f j w)) z)
    (table : Γ ⊢[PRAAx] projectedTable f p I d w A) (hj : Γ ⊢[PRAAx] lt j (succ d))
    (image : Γ ⊢[PRAAx] jetMap μ (succ d) z A ≐ B) :
    Γ ⊢[PRAAx] inst2 g (inst2 (composeBody f θ) j (pairT w y)) x ≐ entry B j := by
  unfold projectedTable at table
  ipra_specialize table at j as e with [hj] using [subst_scalarVector,subst_inst2,subst_entry]
  exact (congrInst2 g (compose_body f θ j w y) (.eqRefl x)).eqTrans
    (factor.eqTrans ((congrInst2 μ e (.eqRefl z)).eqTrans
      ((jet_map_at μ (succ d) z A j hj).eqSymm.eqTrans (entry_congr image (.eqRefl j)))))

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

/-- Evaluation at a nilpotent element of order `I` is a coefficient homomorphism out of a packet
of degree `I` whose generator has `I`-th power zero. -/
theorem nilpotent_eval_hom (q I R₀ S₀ J r s X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hI : Γ ⊢[PRAAx] le two I) (hR₀ : Γ ⊢[PRAAx] lt R₀ (pw q I))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (rel : Γ ⊢[PRAAx] generatorPower q I R₀ S₀ I ≐ coeffZero q I)
    (nil : Γ ⊢[PRAAx] coeffPower q J r s X I ≐ coeffZero q J) :
    Γ ⊢[PRAAx] coeffHom packedEvalBody q I R₀ S₀ q J r s (packedEvalData q J r s X I) := by
  unfold generatorPower at rel
  exact monic_eval_hom q I R₀ S₀ J r s X hq hI hR₀ hJ hr
    ((monic_eval_congr _ _ _ _ _ _ rel).eqTrans
      ((monic_eval_zero q J r s X I (le_trans Common.one_le_two hq)).eqTrans nil.eqSymm))

variable [PackedMonicCoefficients]

/-- The residue of the evaluation at the tower parameter of a vector `B` of length `D` is the
evaluation, at the residue of the tower parameter, of the first `I` coordinates of `B` modulo
`p`. -/
theorem tower_residue_eval_parameter (p q F G N A D I E a S T U0 B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
    let X := packedEval q F R S (basis q F one) (succ a) A
    let Xr := packedEval p G r T (basis p G one) (succ a) A
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (packedEval q F R S X D B) x ≐
      packedEval p G r T Xr I (scalarVector p I one B) := by
  intro R r x X Xr
  have posp := le_trans Common.one_le_two hp
  have posq := le_trans Common.one_le_two hq
  have hG1 := le_trans Common.one_le_two hG
  have hr : Γ ⊢[PRAAx] lt r (pw p G) := generator_relation_lt p G _ posp
  have res := tower_residue_parameter p q F G N A D I E a S T U0 hp hq hd hF hFD size hG hGI hIE
    haN lead high
  dsimp only at res
  have hom := res.andE₁
  have px : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) X x ≐ Xr :=
    (coeff_map_packed_eval _ q F R S p G r T x (basis q F one) (succ a) A posq posp hom).eqTrans
      (packed_eval_point_congr p G r T (succ a) A res.andE₂.andE₁)
  exact (coeff_map_packed_eval _ q F R S p G r T x X D B posq posp hom).eqTrans
    ((packed_eval_point_congr p G r T D B px).eqTrans
      ((packed_eval_length_congr p G r T Xr B hIE.eqSymm).eqTrans
        ((packed_eval_nilpotent p G r T Xr I E B hp hG1 hr res.andE₂.andE₂).eqTrans
          ((packed_eval_scalar_vector p G r T Xr I one B posp).eqTrans
            (monic_eval_reduced p G r T Xr I B posp)).eqSymm)))

/-- The same in the form of the two evaluation maps. -/
theorem tower_residue_factor_at (p q F G N A D I E a S T U0 B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
    let X := packedEval q F R S (basis q F one) (succ a) A
    let Xr := packedEval p G r T (basis p G one) (succ a) A
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody)
        (inst2 packedEvalBody B (packedEvalData q F R S X D)) x ≐
      inst2 packedEvalBody (scalarVector p I one B) (packedEvalData p G r T Xr I) := by
  intro R r x X Xr
  refine (congrInst2 _ (monic_eval_at q F R S X D B) (.eqRefl x)).eqTrans ?_
  exact (tower_residue_eval_parameter p q F G N A D I E a S T U0 B hp hq hd hF hFD size hG hGI hIE
    haN lead high).eqTrans (monic_eval_at p G r T Xr I _).eqSymm

#print axioms reduced_coefficient_factor
#print axioms nilpotent_eval_hom
#print axioms tower_residue_eval_parameter
#print axioms tower_residue_factor_at

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
