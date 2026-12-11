import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddRows

/-! The ordinary odd quadratic theta comparison in iPRA. Each time in
the compact interval admits a single Fourier grid shared by all residues
and extending both of the prescribed finite observations. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddPoisson

open_ipra
open TwistThetaOddFejerFunding (panelFloor)
open TwistThetaOddMeshSchedule (accuracy phase phase_guards)
open TwistThetaOddPeriodizedCofinalFourier (grid)
open TwistThetaOddReciprocalPayment (charge)
open TwistThetaOrdinaryGaussClock (energyClock)
open TwistThetaOrdinaryOddAccuracy (bits)
open TwistThetaOrdinaryOddRows (rows)
open TwistThetaOrdinaryOddSchedule (prefixLength prefix_guards snapshot snapshot_guards
  count count_guards floor grid_guards)
open TwistThetaOrdinaryOddSpatialFunding (head requiredClock coefficient_guards)
open TwistThetaOrdinaryOddSpatialNamed (numeratorSquare denominatorSquare)
open TwistThetaOrdinaryPoissonInterval (atTime interval)

variable {n : ℕ} {Γ : List (Fm PTm n)}

set_option maxHeartbeats 650000 in
/-- Choose the two prefixes, then the root snapshot, then the grid and
finally its phase clock. No lower bounds on the input cutoffs are needed. -/
theorem at_time (P U V D z N S p q : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one)
    (class7 : Γ ⊢[PRAAx] rem P (num 8) ≐ num 7)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D) (time : Γ ⊢[PRAAx] le U V)
    (back : Γ ⊢[PRAAx] le V (num 16*(P*U))) :
    Γ ⊢[PRAAx] atTime true P U V D z N S p q := by
  let t := bits (num 14) P D
  let K := head P N one (num 16) t
  let R := requiredClock P N U one (num 16) t z
  let F := prefixLength P S t
  let W := charge t F V z (num 16)
  let h := snapshot R W
  let c := numeratorSquare h P U
  let d := denominatorSquare h V
  have hP := le_trans Common.one_le_two hp.andE₁
  ipra_rcases prefix_guards (Γ := Γ) P S t as ⟨hF, high, tail⟩
  ipra_rcases snapshot_guards (Γ := Γ) R W as ⟨root, denom, snap⟩
  have hd := (coefficient_guards h P U V hP hU hV).andE₂
  let j := count P t F c d
  let J := P*j
  let a := accuracy t J c d (floor K R W p q d J)
  let M := panelFloor t a J c d
  let g := grid M a J c d z
  let l := phase t a J c d z M (energyClock P D)
  ipra_rcases count_guards P t F c d hP as ⟨hj, before, early, modes⟩
  ipra_rcases grid_guards t J c d z K R W p q hd modes as
    ⟨fine, height, spatial, reference, pi, afterP, afterQ, value, sample, dual⟩
  ipra_rcases phase_guards (Γ := Γ) t a J c d z M (energyClock P D) as ⟨energy, roots, fourier, precise⟩
  exact (TwistThetaOrdinaryOddAccuracy.at_time P U V D z N S p q (num 14) F g.clock h g.height l
    hp odd class7 hU hV hD time back high afterP afterQ energy) height root value spatial
    ((rows P U V z t F h j a M l hP hU time back hF hj before tail early) modes fine
      (le_refl _) roots fourier precise dual denom snap reference pi sample)

/-- All time numerators in the compact interval, at arbitrary positive
denominator and accuracy. The Fourier choices are local to the time. -/
theorem on_interval (P V D z N S p q : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one)
    (class7 : Γ ⊢[PRAAx] rem P (num 8) ≐ num 7)
    (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] interval true P V D z N S p q := by
  unfold interval
  ipra_enter [hU, time, back] with [hp, odd, class7, hV, hD]
    using [AnalyticNumberTheory.Fermat.subst_prime, par, rem, subst_ap2]
  ipra_scope U sh Δ shifting [P, V, D, z, N, S, p, q]
  exact at_time P' U V' D' z' N' S' p' q' hp odd class7 hU hV hD time back

#print axioms at_time
#print axioms on_interval

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddPoisson
