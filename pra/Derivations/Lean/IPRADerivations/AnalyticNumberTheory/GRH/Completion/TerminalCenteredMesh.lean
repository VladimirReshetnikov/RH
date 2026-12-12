import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSmoothedMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainLogMesh

/-! Compare the centered numerator halves after exactly re-expressing
the old center sample at the new factorial denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCenteredMesh

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open PrimeRemainderHarmonicBound (SmoothingData logNum remainderPos remainderNeg)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalSmoothedMesh (withMesh)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual positive numerator moves by the full smoothed prime
charge, while its center contribution agrees exactly after scaling. -/
theorem positive (s : SmoothingData) (M L : PTm 1) (y V c c' : PTm n)
    (hM : Γ ⊢[PRAAx] le one (scalarAt s.mesh y)) (hM' : Γ ⊢[PRAAx] le one (scalarAt M y))
    (vM : Γ ⊢[PRAAx] le V (scalarAt s.mesh y)) (vM' : Γ ⊢[PRAAx] le V (scalarAt M y))
    (fac : Γ ⊢[PRAAx] le (succ (scalarAt s.cutoff y)*scalarAt s.mesh y*V) (fact (scalarAt s.horizon y)))
    (fac' : Γ ⊢[PRAAx] le (succ (scalarAt s.cutoff y)*scalarAt M y*V) (fact (scalarAt L y)))
    (centre : Γ ⊢[PRAAx] fact (scalarAt L y)*c ≐ fact (scalarAt s.horizon y)*c') :
    let N := scalarAt s.cutoff y
    let F := fact (scalarAt s.horizon y)
    let G := fact (scalarAt L y)
    let k := phi (scalarAt s.modulus y)
    Γ ⊢[PRAAx] le (V*G*remainderPos s y c)
      (V*F*remainderPos (withMesh s M L) y c'+num 8*(F*G)*(succ N*(N*fact N))*k) := by
  intro N F G k
  have raw := TerminalSmoothedMesh.paid s M L y V hM hM' vM vM' fac fac'
  dsimp only at raw
  have order : Γ ⊢[PRAAx] le (G*c) (F*c') :=
    le_congr centre.eqSymm (.eqRefl _) (le_refl _)
  have combined := add_le_add₂ (mul_le_mul_left k raw) (mul_le_mul_left (V*k*(N*fact N)) order)
  refine le_congr ?_ ?_ combined
  all_goals
    dsimp only [remainderPos,withMesh,N,F,G,k]
    ipra_ring

/-- The actual negative numerator pays only the log of the cutoff.
The totient multiplies the same center at either clock. -/
theorem negative (s : SmoothingData) (M L : PTm 1) (y V c c' : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt s.cutoff y))
    (hM : Γ ⊢[PRAAx] le one (scalarAt s.mesh y)) (hM' : Γ ⊢[PRAAx] le one (scalarAt M y))
    (vM' : Γ ⊢[PRAAx] le V (scalarAt M y))
    (fac : Γ ⊢[PRAAx] le (scalarAt s.cutoff y*scalarAt s.mesh y*V) (fact (scalarAt s.horizon y)))
    (fac' : Γ ⊢[PRAAx] le (scalarAt s.cutoff y*scalarAt M y*V) (fact (scalarAt L y)))
    (centre : Γ ⊢[PRAAx] fact (scalarAt L y)*c ≐ fact (scalarAt s.horizon y)*c') :
    let N := scalarAt s.cutoff y
    let F := fact (scalarAt s.horizon y)
    let G := fact (scalarAt L y)
    Γ ⊢[PRAAx] le (V*G*remainderNeg s y c)
      (V*F*remainderNeg (withMesh s M L) y c'+num 3*(F*G)*(N*fact N)) := by
  intro N F G
  let k := phi (scalarAt s.modulus y)
  have log := TerminalGainLogMesh.integer_log_le N (scalarAt s.mesh y) (scalarAt M y)
    (scalarAt s.horizon y) (scalarAt L y) V hN hM hM' vM' fac fac'
  dsimp only at log
  have order : Γ ⊢[PRAAx] le (G*c) (F*c') :=
    le_congr centre.eqSymm (.eqRefl _) (le_refl _)
  dsimp only [remainderNeg,withMesh,N,F,G,k]
  ipra_le! with [mul_le_mul_left (N*fact N) log,mul_le_mul_left (V*k*(N*fact N)) order] using [N,F,G,k]

/-- The center numerator at factorial L! representing the same
literal rational observation as c at factorial H!. -/
def centreAt (H L c : PTm n) := quo (fact L) (fact H)*c

theorem centre_at (H L c : PTm n) (paid : Γ ⊢[PRAAx] le H L) :
    Γ ⊢[PRAAx] fact L*c ≐ fact H*centreAt H L c :=
  (congrMul (NodeCoefficientsRounding.fact_dvd_fact paid) (.eqRefl c)).eqTrans (mul_assoc _ _ _)

/-- Compare a signed remainder with the same cutoffs and exactly
rescaled centers, paying both prime and logarithm errors on one scale. -/
theorem signed (s : SmoothingData) (M L : PTm 1) (y V cp cn cp' cn' : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt s.cutoff y))
    (hM : Γ ⊢[PRAAx] le one (scalarAt s.mesh y)) (hM' : Γ ⊢[PRAAx] le one (scalarAt M y))
    (vM : Γ ⊢[PRAAx] le V (scalarAt s.mesh y)) (vM' : Γ ⊢[PRAAx] le V (scalarAt M y))
    (fac : Γ ⊢[PRAAx] le (succ (scalarAt s.cutoff y)*scalarAt s.mesh y*V) (fact (scalarAt s.horizon y)))
    (fac' : Γ ⊢[PRAAx] le (succ (scalarAt s.cutoff y)*scalarAt M y*V) (fact (scalarAt L y)))
    (pos : Γ ⊢[PRAAx] fact (scalarAt L y)*cp ≐ fact (scalarAt s.horizon y)*cp')
    (neg : Γ ⊢[PRAAx] fact (scalarAt L y)*cn ≐ fact (scalarAt s.horizon y)*cn') :
    let N := scalarAt s.cutoff y
    let F := fact (scalarAt s.horizon y)
    let G := fact (scalarAt L y)
    let k := phi (scalarAt s.modulus y)
    let t := withMesh s M L
    Γ ⊢[PRAAx] le (V*G*remainderPos s y cn+V*F*remainderNeg t y cp')
      (V*G*remainderNeg s y cp+V*F*remainderPos t y cn'+
        (F*G)*(N*fact N)*(num 3+num 8*(succ N*k))) := by
  intro N F G k t
  have p := positive s M L y V cn cn' hM hM' vM vM' fac fac' neg
  have small := mul_le_mul_right (Γ := Γ) V (mul_le_mul_right (scalarAt s.mesh y) (le_succ_self N))
  have small' := mul_le_mul_right (Γ := Γ) V (mul_le_mul_right (scalarAt M y) (le_succ_self N))
  have back := negative t s.mesh s.horizon y V cp' cp hN hM' hM vM
    (le_trans small' fac') (le_trans small fac) pos.eqSymm
  have reset : withMesh t s.mesh s.horizon = s := by cases s; rfl
  rw [reset] at back
  dsimp only at p back
  refine le_congr (.eqRefl _) ?_ (add_le_add₂ p back)
  dsimp only [N,F,G,k,t,withMesh]
  ipra_ring

#print axioms signed
#print axioms positive
#print axioms negative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCenteredMesh
