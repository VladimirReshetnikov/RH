import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityPaidTable

/-! Pay the normalized Jacobi clocks and the parity clocks together. The numerator cutoff is chosen before the arbitrary increase of precision inside the named rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityPayment

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded bounded)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiNormalizedCofinal (ready cost)
open TerminalVacuumJacobiNormalizedLaw (value scale)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiScheduled (coefficient tail)
open TerminalVacuumJacobiSigmaParityBudget (extent self_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def index (N d m h : PTm n) := coefficient N d (unit m)+h
def angular (k : PTm n) := phasePrecisionFloor k+phaseFloor n
def charge (c e L K : PTm n) :=
  (gaussianClock c e L+two*c*(succ L*succ L))+two*c*(K*K)

def radial (d T m k : PTm n) :=
  (k+T*T)+charge (numerator d k) (denominator k) (tail d (unit m)) (extent T)

theorem times (N d T m h : PTm n) :
    let k := index N d m h
    let q := radial d T m k
    Γ ⊢[PRAAx] le (phasePrecisionFloor h) (angular k) ⋏ le h q ⋏ le h k ⋏ le (T*T) q := by
  intro k q
  have hk : Γ ⊢[PRAAx] le h k := le_add_left _ _
  exact .andI (le_trans (add_le_add_right _ hk) (le_add_right _ _))
    (.andI (le_trans hk (le_trans (le_add_right _ _) (le_add_right _ _)))
      (.andI hk (le_trans (le_add_left _ _) (le_add_right _ _))))

theorem scheduled (N d T m h : PTm n)
    (ht : Γ ⊢[PRAAx] le (tail d (unit m)) T) :
    let k := index N d m h
    let p := angular k
    let q := radial d T m k
    Γ ⊢[PRAAx] ready p q p q k N d (extent T) (tail d (unit m)) (unit m) := by
  intro k p q
  let E := unit m
  let F := cost d*E
  let L := tail d E
  let K := extent T
  let c := numerator d k
  let e := denominator k
  have base : Γ ⊢[PRAAx] le (charge c e L K) (unit q) :=
    le_trans (le_add_left _ _) (self_bound q)
  have g := le_trans (le_add_right (gaussianClock c e L) (two*c*(succ L*succ L)))
    (le_trans (le_add_right _ _) base)
  have orig : Γ ⊢[PRAAx] le (two*c*(succ L*succ L)) (unit q) := le_trans (le_add_left _ _)
    (le_trans (le_add_right _ _) base)
  have main : Γ ⊢[PRAAx] le (two*c*(K*K)) (unit q) := le_trans (le_add_left _ _) base
  have size : Γ ⊢[PRAAx] le L K := le_trans ht (by unfold K extent; ipra_le!)
  have go (A H : PTm n) (ha : Γ ⊢[PRAAx] le (TerminalVacuumJacobiFullCofinal.clock A d F) k)
      (hh : Γ ⊢[PRAAx] le L H) (pay : Γ ⊢[PRAAx] le (two*c*(H*H)) (unit q)) :
      Γ ⊢[PRAAx] TerminalVacuumJacobiFullCofinal.ready p q k A d H F :=
    .andI hh (.andI (le_trans (add_le_add_right _ ha) (le_add_right _ _))
      (.andI (le_trans ha (le_trans (le_add_right _ _) (le_add_right _ _))) (.andI ha pay)))
  exact .andI (go N K (le_trans (le_add_right _ _) (le_add_right _ _)) size main)
    (.andI (go one (succ L) (le_trans (le_add_left _ _) (le_add_right _ _)) (le_succ_self _) orig)
      (.andI (le_add_left _ _) g))

#print axioms times
#print axioms scheduled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityPayment
