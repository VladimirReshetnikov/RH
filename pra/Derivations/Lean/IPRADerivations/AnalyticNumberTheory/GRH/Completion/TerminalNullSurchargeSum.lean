import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSurchargeBound
import IPRADerivations.Foundations.SeparableMatrixOffset
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDirectedCredits
import IPRADerivations.Foundations.GcdSubstitution

/-! # Sum the offset and collision charges on the routed matrix

The uniform charge uses only the number of exponents below N.
The separate collision sum still uses the actual routed partner,
its weight and both marks for every site and column. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Algebra.FiniteSeries
  (activeGapBody active_gap_at activeCount active_count_cut positiveGaps)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.NaturalMinimum (minimum)
open LeanProofs.IPRA.Foundations.SeparableMatrixBound
  (byColumns subst_byColumns columnCap subst_columnCap matrix_cap_sum)
open ReducedResidues (label subst_label forwardTable subst_forwardTable)
open TerminalLocalPrimeGain (multiplicity)
open TerminalOriginalPrimeGainSum (subst_multiplicity)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def collisionData (p q D places x N b M R E : PTm k) :=
  pairT (pairT (pairT p q) (pairT D places)) (pairT (pairT (pairT x N) (pairT b M)) (pairT R E))
ipra_subst collisionData

def collisionMatrix : PTm 3 :=
  let z := fstT (var 2)
  let y := fstT (sndT (var 2))
  let w := sndT (sndT (var 2))
  let D := fstT (sndT z)
  let M := sndT (sndT y)
  let t := entry (entry (fstT w) (var 1)) (var 0)
  collisionFee (fstT (fstT z)) (sndT (fstT z)) (sndT (sndT z))
    (fstT (fstT y)) (sndT (fstT y)) (fstT (sndT y))
    (label D (var 0)) (label D t) (entry M (var 0)) (entry M t) (entry (sndT w) (var 1))

theorem collision_matrix_at (p q D places x N b M R E s a : PTm k) :
    let t := entry (entry R a) s
    Γ ⊢[PRAAx] inst2 (colB collisionMatrix) s (pairT a (collisionData p q D places x N b M R E)) ≐
      collisionFee p q places x N b (label D s) (label D t) (entry M s) (entry M t) (entry E a) := by
  dsimp only
  rw [inst2_colB]
  ipra_eval [collisionMatrix,collisionData,subst_collisionFee,subst_label,subst_entry]

def collisionSum (μ p q D places x N b M E r : PTm k) :=
  μ*byColumns collisionMatrix (phi D) r
    (collisionData p q D places x N b M (forwardTable p D E r) E)

ipra_subst collisionSum [subst_byColumns,subst_collisionData,subst_forwardTable,phi]

theorem total_surcharge_bound (d p q D places x N b M m B H E r : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one) :
    let A := residueOrders D q x b
    let W := residueWeights D places x N b
    let R := forwardTable p D E r
    let y := creditParams d p N M A W m B H R E
    let μ := multiplicity d p one
    Γ ⊢[PRAAx] le (totalCredit true (phi D) r y)
      (activeCount p N E r*(μ*fact N*(B+H))*phi D + collisionSum μ p q D places x N b M E r) := by
  intro A W R y μ
  refine matrix_cap_sum (creditMatrix true) collisionMatrix activeGapBody (phi D) r
    y (collisionData p q D places x N b M R E) (pairT p (pairT N E)) (μ*fact N*(B+H)) μ ?_
  ipra_enter [ha] with [hp,hD,hx,hN,hb,div,cop]
    using [A,W,R,y,μ,subst_columnCap,subst_residueOrders,subst_residueWeights,subst_forwardTable,
      subst_creditParams,subst_collisionData,subst_multiplicity,↓Gcd.subst_gcd,subst_inst2,phi,fact,dvd,rem,subst_ap2]
  unfold columnCap
  ipra_enter [hs] with [hp,hD,hx,hN,hb,div,cop,ha]
    using [subst_residueOrders,subst_residueWeights,subst_forwardTable,subst_creditParams,
      subst_collisionData,subst_multiplicity,↓Gcd.subst_gcd,subst_inst2,phi,fact,dvd,rem,subst_ap2]
  ipra_rw [credit_matrix_at,active_gap_at,collision_matrix_at]
  exact surcharge_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hD hx hN hb div hs
    (forward_partner (Syn.shift (Syn.shift p)) _ _ _ _ _ hD cop ha hs).andE₁

/-- T can be any upper bound for the first index at or beyond N.
With T = 0 only the separately recorded collision term remains. -/
theorem positive_surcharge_bound (d p q D places x N b M m B H u r T : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one) (far : Γ ⊢[PRAAx] le N (pw p (succ (u*T)))) :
    let E := positiveGaps u r
    let A := residueOrders D q x b
    let W := residueWeights D places x N b
    let R := forwardTable p D E r
    let y := creditParams d p N M A W m B H R E
    let μ := multiplicity d p one
    Γ ⊢[PRAAx] le (totalCredit true (phi D) r y)
      (μ*fact N*minimum r T*phi D*(B+H) + collisionSum μ p q D places x N b M E r) := by
  intro E A W R y μ
  have sum := total_surcharge_bound d p q D places x N b M m B H E r hp hD hx hN hb div cop
  have small := active_count_cut p N u r T hp far
  exact le_trans sum (Common.add_le_add
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right (phi D)
      (mul_le_mul_right (μ*fact N*(B+H)) small))) (le_refl _))

#print axioms collision_matrix_at
#print axioms subst_collisionSum
#print axioms total_surcharge_bound
#print axioms positive_surcharge_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
