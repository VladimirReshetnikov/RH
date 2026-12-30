import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussGrid
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.GaussianCyclotomicProjection

/-! # The quadratic Gauss shell before any change of coordinates

The primitive evaluations of one extremal polynomial occur directly
in the input vector. Projecting onto those entries gives an escape
estimate which can be transported through successive matrix actions. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussInput

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.Combinatorics.SignedBoxGrid (block offset bounded selected)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell (size word witness)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianConstantName (constantF)
open GaussianCyclotomicVector (pack index key samples_at subst_pack)
open GaussianEnergyShell (vector threshold)
open GaussianNamedCoordinateProjection (selector)
open GaussianNamedCyclotomicMeasure (budget subst_budget)
open GaussianNamedQuadraticPolynomial (coefficients)
open GaussianNamedQuadraticTable (slot slot_at)
open GaussianQuadraticBoxTable (rows subst_rows)
open TerminalVacuumCyclotomicPowers (cap)
open TerminalVacuumQuadraticGaussBox (scale vector_of_measurements)
open TerminalVacuumQuadraticGaussGrid (observations readAt)
open TerminalVacuumQuadraticGaussName (nameF point_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def input (L P d r w : PTm n) := pack P (pred (phi P)) (rows L (phi P) r w d)

def cost (L P : PTm n) :=
  budget constantF selector index key (L*phi P) (phi P) L (pairT (phi P) zero)

def factor (L P d : PTm n) := scale P d (cost L P)

def limit (L P d : PTm n) := two*factor L P d

ipra_subst input [subst_pack,subst_rows,phi,subst_ap2,PTm.subst_pred]
ipra_subst cost [subst_budget,phi,subst_ap2]
ipra_subst factor [scale,subst_cost,TerminalVacuumQuadraticGaussBasis.subst_radius,
  GaussianCyclotomicRecovery.amplification,TerminalVacuumCyclotomicPrimitiveInverse.entryCap,
  TerminalVacuumCyclotomicPrimitiveCramer.coefficientCap,GaussianScalarCramerBound.subst_cost,
  TerminalVacuumCyclotomicPrimitiveCramer.subst_matrixCap,TerminalVacuumCyclotomicPrimitiveCramer.inverseCap,
  TerminalVacuumCyclotomicPairSeparation.denominator,TerminalVacuumCyclotomicPairSeparation.productDenominator,
  CharacterRootSeparation.separationDenominator,CharacterRootQuarterSeparation.halfTurnDenominator,
  CharacterRootQuarterFactors.separationFactor,cap,phi,pw,two,one,subst_ap2,PTm.subst_num]
ipra_subst limit [subst_factor,two]

theorem factor_positive (L P d : PTm n) : Γ ⊢[PRAAx] le one (factor L P d) :=
  Common.one_le_succ _

theorem limit_positive (L P d : PTm n) : Γ ⊢[PRAAx] le one (limit L P d) :=
  Common.one_le_two_mul _ (factor_positive L P d)

theorem shell_vector (E : PTm 3) (L P d r p t base : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (cut : Γ ⊢[PRAAx] le (threshold (GaussianOrderedTimeShell.rank base) (limit L P d)) (fstT base))
    (ht : Γ ⊢[PRAAx] lt t (size E (L*phi P) r p)) :
    Γ ⊢[PRAAx] vector observations readAt (L*phi P)
      (input L P d r (word E (L*phi P) r p t)) r base (limit L P d) := by
  let m := phi P
  let w := word E (L*m) r p t
  let k := witness (L*m) r w
  let j := quo k m
  let i := rem k m
  let A := block L m r w zero
  let B := offset L m r
  let C := block L m r w (L*m)
  let a := coefficients nameF
  let x := rows L m r w d
  have hm := phi_positive hP
  have pick := selected E L m r p t hm ht
  ipra_rcases pick as ⟨hj,hi,top⟩
  have hf := GaussianCyclotomicVector.regular a slot L P (pred m) x hP
    (GaussianQuadraticBoxTable.regular nameF L m r w d hm
      (point_name d (le_trans Common.one_le_two hd.andE₁)))
  have obs := samples_at a slot L P (pred m) x j _ zero hf hj (slot_at j r d A B C B)
  have measured := GaussianCyclotomicProjection.measure a observations readAt index key
    (L*m) (input L P d r w) (pairT m zero) L j P (pred m) cap _ hf hj obs
  have ha := bounded L m r w zero j i hj hi
  have hc := bounded L m r w (L*m) j i hj hi
  exact vector_of_measurements observations constantF readAt selector index (L*m)
    (input L P d r w) (inst2 key j (pairT m zero)) (cost L P) P d r
    (entry A j) (entry B j) (entry C j) (entry B j) i base hP hd class7 cut hf
    (.impI (.andI measured.wk (.andI hi.wk (.andI ha.wk (.andI hc.wk top.wk)))))

#print axioms factor_positive
#print axioms limit_positive
#print axioms shell_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussInput
