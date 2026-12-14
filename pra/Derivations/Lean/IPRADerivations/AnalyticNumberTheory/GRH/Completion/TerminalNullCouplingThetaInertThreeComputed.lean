import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertThreeTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShiftedEmbedding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShiftedThree
import IPRADerivations.Algebra.DividedPowers.SepticThreeTransport
import IPRADerivations.Algebra.DividedPowers.SepticScalars
import IPRADerivations.Algebra.DividedPowers.SepticTables

/-! # The inert local tests at three with computed inputs

Use degree eight for the signed root and degree sixteen for
its extension. Evaluate the same curve there and place its
correction, speed and four polynomial tables in that ring.
The even projection recovers the logarithmic rows downstairs. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open LeanProofs.IPRA.PTm (num)
open Primes (prime)
open Coefficients
open TableRing OrdinaryRing
open RationalMap
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_three_computed (d S s : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let p : PTm n := num 3
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let u := pred q * primePowerInverse p k two
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L two)
    let X := MonicBasis.basis q D one
    let j := primePowerInverse p k (num 32)
    let a := septicThreeCoefficient q D R S X j k
    let K := septicThreeRadical q D R S j k
    let h := septicThreeWeight q D R S K k
    let J := two*D
    let r := shiftedRelation q p D u
    let Y := shiftedParameter q p D s u
    let γ := MonicBasis.basis q J one
    let x := shiftedData q p D s u
    let y := evenShiftData q D R S
    let i := imaginaryLift q J r s γ Y j (num 8*k)
    let M := inst2 monicEvalBody K x
    let α := septicAlpha q J r s i M
    let A := septicTableA q J r s M
    let B := septicTableB q J r s M
    let C := septicTableC q J r s i M
    let Z := linearSpeed q J r s one one α
    let z := coeffLift p k J r s Z
    let g := polynomialMapAction q J r s d (inst2 monicEvalBody a x) (num 11) A B C
    let E := inertCoordinate monicEvalBody evenRetraction p k D D d a J r s x y one one α g
    Γ ⊢[PRAAx] splitCoeffMap monicEvalBody evenRetraction q D R S J r s x y ⋏
      inverseNormResidue p k J r s Z two (septicNormError q J r s α) ⋏
      parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      integralTwist p k J r s d two z two
        (jetMap monicEvalBody (succ d) x (curveSeries p k D R S X d a h)) ⋏
      inertLogResult p d R S V a h (inertLogCoefficient p d R S (L u) a E) := by
  intro p k q D u R L V X j a K h J r Y γ x y i M α A B C Z z g E
  have hk := le_trans hd (le_add_right d d)
  have hq : Γ ⊢[PRAAx] le two q := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk)
  have hD : Γ ⊢[PRAAx] le two D := inert_three_width
  have dim := le_trans Common.one_le_two hD
  have hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) dim
  have hom := shifted_hom q p D S u s hq hD
  have maps := shifted_split_linear q p D S u s hq hD
  let split := maps.andE₁
  let c : TableContext Γ := ⟨q,D,R,S,one,hq,dim,hR⟩
  let b : TableContext Γ := ⟨q,J,r,s,d,hq,split.andE₁,split.andE₂.andE₁⟩
  have hi : constantTable b i ^ 2 = -1 := shifted_three_imaginary k s d hk hd
  obtain ⟨hs,ha,_⟩ := inert_three_curve k S one hk
  obtain ⟨curve,square,fixed,weight⟩ :=
    septic_three_transport c b monicEvalBody x hom (le_refl _) k a K rfl hk ha hs
  obtain ⟨hα,sq,norm,he,balance,speed,shift⟩ :=
    septic_scalars b i M (inst2 monicEvalBody h x) hd hi square fixed weight
  let P := septicTableP q J r s M
  let e := septicShift q J r s M
  let w := septicCorrection q J r s M
  refine .andI split (.andI (septic_norm_three k J r s α hk b.hF b.hR sq) ?_)
  refine inert_three_tests monicEvalBody evenRetraction d S J r s x y α A B C h P e w hd
    split maps.andE₂ (septic_table_a_initial q J r s M) (septic_table_b_initial q J r s M)
    hα (septic_table_p_initial q J r s M) norm he balance ?_
  refine ⟨constantTable b i,constantTable b M,hi,square,curve,speed,?_,
    septic_table_a b M,septic_table_b b M,septic_table_c b i M,septic_table_p b M⟩
  rw [constant_table_zero] at shift
  norm_num at shift
  exact shift

#print axioms inert_three_computed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
