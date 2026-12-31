import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMaximalCover
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingGramIndex

/-! # Covering a finite table at the ordinary maximal level

The program uses only the global and local frames. Its reference
rows will also serve to measure principal level transitions. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 62000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicFrame (classArgs covered frameCount frameTable frame_count maximal_cover)
open FinalLevelPlaceCount (fullCount)
open OrdinaryTwistParameter (coefficient coefficient_spec)
open PrimeRemainderAdmissibleConductor (conductor)
open RationalDoubleCoset (traceBasis trace_basis)
open RationalMatrixAlgebra (matEq_refl)
open RationalQuadratic (certificate certificate_valid)
open TerminalLiftKernel.Program (traceEnergy traceRadius energy_radius trace_budget class_count
  indexCost maximal classes)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem trace_basis_at_level (d X : PTm n) (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    let T := atLevel d X
    Γ ⊢[PRAAx] traceBasis T.E T.a T.C (two*fullCount (num 18480) X) := by
  have v := certificate_valid (coefficient_spec res).andE₁
  exact trace_basis (atLevel d X) _ (OrdinaryTraceExtension.tables_valid _ _ v)
    (dimension d X) (OrdinaryTraceExtension.tables_unit (certificate (coefficient d) d) _ _
      (matEq_refl _ _ _))

def classCover (Y L mask : PTm 2) (N d X U D x i : PTm n) :=
  let P := conductor (num 18480) X
  let T := atLevel d X
  let b := traceRadius P d U
  let z := classArgs T.E T.C P U D x
  le (frameCount Y L mask N T.E T.C P U D b x) (classes X) ⋏
    (frameTable Y L mask N T.E T.a T.C P U D (U*traceEnergy P d U) x ⟶
      lt i N ⟶ neg (inst2 mask i z ≐ zero) ⟶ covered Y L mask N T.E T.a T.C P U D b x i)

theorem class_cover (Y L mask : PTm 2) (N d X U D x i : PTm n)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (hx : Γ ⊢[PRAAx] le (num 62501) X) (hd : Γ ⊢[PRAAx] le d X)
    (hp : Γ ⊢[PRAAx] le one (conductor (num 18480) X))
    (hf : Γ ⊢[PRAAx] le (fullCount (num 18480) X) (pw X (num 12)))
    (hu : Γ ⊢[PRAAx] le U (pw X (num 7))) :
    Γ ⊢[PRAAx] classCover Y L mask N d X U D x i := by
  let P := conductor (num 18480) X
  let T := atLevel d X
  let b := traceRadius P d U
  unfold classCover
  refine .andI ?_ ?_
  · have budget := trace_budget X P U one d b hx hf hu (pw_one_le Common.one_le_two _) hd (le_refl _)
    have factor := pw_one_le (Γ := Γ) (le_refl one) (indexCost (phi P) U)
    have step := mul_le_mul_left (pw (succ (b+b)) (maximal (phi P) U)) factor
    exact le_trans (frame_count Y L mask N T.E T.C P U D b x)
      (le_trans (le_congr ((mul_comm _ _).eqTrans (one_mul _)) (.eqRefl _) step) (class_count _ _ _ _ _ budget))
  ipra_enter [t,hi,ai] with [res,hp]
  have c := coefficient_spec res
  have cap := energy_radius P d U (coefficient d) hp c.andE₂.andE₁ c.andE₂.andE₂.andE₁
  exact maximal_cover Y L mask N T.E T.a T.C P U D _ _ b x i (trace_basis_at_level d X res) t
    (AnalyticNumberTheory.Order.phi_positive hp) (metric_weight d X) cap hi ai

#print axioms trace_basis_at_level
#print axioms class_cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
