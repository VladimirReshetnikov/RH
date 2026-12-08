import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualLaplaceFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDyadicLaplaceStep

/-!
# The far-node inequality from the position of the node

`ActualLaplaceFloor.farNode g M x A` states that the Taylor argument of the node `M` of the
actual dyadic Laplace quadrature is at least `A`:

  `A · (v · H!) ≤ u · (S(n_M · m, H!) ∸ S(b · m, H!))`,

with the shift `u/v`, the dyadic denominator `b`, the node numerator `n_M`, the mesh factor `m`,
the harmonic horizon `H` and `S(N, F) = ∑_{j<N} ⌊F/(j+1)⌋`. This module derives it from three
order relations between the parameters, by a lower bound for the floor-quotient harmonic sums.

* `harmonic_suffix_lower`: `r·F ≤ (A+r)·(S(A+r,F) ∸ S(A,F)) + r·(A+r)` (each quotient
  `⌊F/(j+1)⌋` is at least `F/(j+1) - 1` and `j+1 ≤ A+r`);
* `harmonic_doubling`: `F ≤ 2·(S(2A,F) ∸ S(A,F)) + 2A` for `A ≥ 1`;
* `harmonic_doublings`: `k·F ≤ 2·(S(2^k·A,F) ∸ S(A,F)) + 2·2^k·A` for `A ≥ 1`, by
  quantifier-free induction on `k`;
* `far_node_of_doublings`: `farNode g M x A` under `sourceReady g x` and

  - `2^k · b ≤ n_M`              (the node `M` lies `k` doublings to the right of the base point),
  - `2 · 2^k · (b·m) ≤ H!`       (the horizon exceeds the mesh at the node),
  - `2·A·v + u ≤ u·k`            (the number of doublings pays the floor: `k ≥ 2A/(u/v) + 1`).

  These say that the logarithm of the node is at least `(k-1)/2 ≥ A·v/u`.

Not proved here: the three order relations, which constrain the window, the horizon and the
shift of the grid.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualLaplaceFarNode

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB S_at_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open ActualLaplaceFloor (farNode)
open PrimeRemainderDyadicCutoffBound (dyadic_mesh_factor right_cutoff_bounds)
open PrimeRemainderDyadicLaplaceQuadrature (Grid meshScale nodeDen nodeNum sourceReady)
open PrimeRemainderFractionalHarmonicLog (fractionalLog)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### A lower bound for a harmonic suffix -/

private def lowerLaw (A F r : PTm n) : Fm PTm n :=
  le (r*F) ((A+r)*monus (S (A+r) F) (S A F)+r*(A+r))
ipra_subst lowerLaw [S]

/-- A finite harmonic suffix of length `r` after `A`, with integer quotient weights, is at
least `r·F/(A+r) - r`, with the denominator cleared. -/
theorem harmonic_suffix_lower (A F r : PTm n) :
    Γ ⊢[PRAAx] le (r*F) ((A+r)*monus (S (A+r) F) (S A F)+r*(A+r)) := by
  have all : Γ ⊢[PRAAx] .all (lowerLaw (Syn.shift A) (Syn.shift F) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_lowerLaw]
    · unfold lowerLaw
      exact le_congr (zero_mul F).eqSymm (.eqRefl _) (zero_le _)
    · let a := Syn.shift A
      let f := Syn.shift F
      let i : PTm (n+1) := var 0
      let Δ := lowerLaw a f i :: Γ.map Fm.shift
      let e := monus (S (a+i) f) (S a f)
      let q := quo f (succ (a+i))
      have start : Δ ⊢[PRAAx] S (a+i) f ≐ S a f+e := eq_add_of_le (S_mono f (le_add_right a i))
      have read : Δ ⊢[PRAAx] S (a+succ i) f ≐ S (a+i) f+q :=
        (congrAp2 (sumF hB) (add_succ a i) (.eqRefl f)).eqTrans (S_at_succ (a+i) f)
      have next : Δ ⊢[PRAAx] monus (S (a+succ i) f) (S a f) ≐ e+q :=
        Common.monus_of_eq (read.eqTrans ((congrAdd start (.eqRefl q)).eqTrans (add_assoc _ _ _)))
      have old : Δ ⊢[PRAAx] le (i*f) ((a+i)*e+i*(a+i)) := Prf.hyp0
      have top : Δ ⊢[PRAAx] le f (succ q*succ (a+i)) :=
        (right_cutoff_bounds f (succ (a+i)) (Common.one_le_succ _)).andE₂.andE₁
      have grow : Δ ⊢[PRAAx] le ((a+i)*e+i*(a+i)+succ q*succ (a+i)) (succ (a+i)*(e+q)+succ i*succ (a+i)) :=
        le_of_eq_add (d := e+i) (by ipra_ring)
      exact le_congr (succ_mul i f).eqSymm
        (congrAdd (congrMul (add_succ a i).eqSymm next.eqSymm) (congrMul (.eqRefl _) (add_succ a i).eqSymm))
        (le_trans (add_le_add₂ old top) grow)
  change Γ ⊢[PRAAx] lowerLaw A F r
  ipra_simpa_inst [subst_lowerLaw] using all.allE r

/-- One doubling of the cutoff adds at least `F/2 - A` to the harmonic sum. -/
theorem harmonic_doubling (A F : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le F (two*monus (S (A+A) F) (S A F)+two*A) :=
  Common.mul_cancel_le hA (le_congr (.eqRefl _) (by ipra_ring) (harmonic_suffix_lower A F A))

private def doubleLaw (A F k : PTm n) : Fm PTm n :=
  le (k*F) (two*monus (S (pw two k*A) F) (S A F)+two*(pw two k*A))
ipra_subst doubleLaw [S]

/-- `k` doublings of the cutoff add at least `k·F/2 - 2^k·A` to the harmonic sum. -/
theorem harmonic_doublings (A F k : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le (k*F) (two*monus (S (pw two k*A) F) (S A F)+two*(pw two k*A)) := by
  have all : Γ ⊢[PRAAx] .all (doubleLaw (Syn.shift A) (Syn.shift F) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_doubleLaw]
    · unfold doubleLaw
      exact le_congr (zero_mul F).eqSymm (.eqRefl _) (zero_le _)
    · let a := Syn.shift A
      let f := Syn.shift F
      let i : PTm (n+1) := var 0
      let Δ := doubleLaw a f i :: Γ.map Fm.shift
      let P := pw two i*a
      let e := monus (S P f) (S a f)
      let δ := monus (S (P+P) f) (S P f)
      have ha : Δ ⊢[PRAAx] le one a := by simpa [Δ,a,Fm.shift,Syn.shift,one] using hA.shift.wk
      have hpow : Δ ⊢[PRAAx] le one (pw two i) := unit_positive i
      have hP : Δ ⊢[PRAAx] le one P := positive_product _ _ hpow ha
      have below : Δ ⊢[PRAAx] le a P := le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a hpow)
      have start : Δ ⊢[PRAAx] S P f ≐ S a f+e := eq_add_of_le (S_mono f below)
      have read : Δ ⊢[PRAAx] S (P+P) f ≐ S P f+δ := eq_add_of_le (S_mono f (le_add_right P P))
      have next : Δ ⊢[PRAAx] monus (S (P+P) f) (S a f) ≐ e+δ :=
        Common.monus_of_eq (read.eqTrans ((congrAdd start (.eqRefl δ)).eqTrans (add_assoc _ _ _)))
      have double : Δ ⊢[PRAAx] pw two (succ i)*a ≐ P+P :=
        (congrMul (pw_succ two i) (.eqRefl a)).eqTrans (by dsimp only [P]; ipra_ring)
      have target : Δ ⊢[PRAAx] monus (S (pw two (succ i)*a) f) (S a f) ≐ e+δ :=
        (congrMonus (congrAp2 (sumF hB) double (.eqRefl f)) (.eqRefl _)).eqTrans next
      have old : Δ ⊢[PRAAx] le (i*f) (two*e+two*P) := Prf.hyp0
      have step : Δ ⊢[PRAAx] le f (two*δ+two*P) := harmonic_doubling P f hP
      have regroup : Δ ⊢[PRAAx] two*e+two*P+(two*δ+two*P) ≐ two*(e+δ)+two*(P+P) := by ipra_ring
      exact le_congr (succ_mul i f).eqSymm
        (regroup.eqTrans (congrAdd (congrMul (.eqRefl two) target.eqSymm) (congrMul (.eqRefl two) double.eqSymm)))
        (add_le_add₂ old step)
  change Γ ⊢[PRAAx] doubleLaw A F k
  ipra_simpa_inst [subst_doubleLaw] using all.allE k

/-! ### The far-node inequality -/

/-- The Taylor argument of the node `M` is at least `A` if the node lies `k` doublings to the
right of the base point, the horizon exceeds the mesh at the node, and `2·A·v + u ≤ u·k`. -/
theorem far_node_of_doublings (g : Grid) (M x A k : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x)
    (reach : Γ ⊢[PRAAx] le (pw two k*nodeDen g x) (nodeNum g M x))
    (large : Γ ⊢[PRAAx] le (two*(pw two k*(nodeDen g x*meshScale g x))) (fact (scalarAt g.source.horizon x)))
    (count : Γ ⊢[PRAAx] le (two*A*scalarAt g.shiftDenominator x+scalarAt g.shiftNumerator x)
      (scalarAt g.shiftNumerator x*k)) :
    Γ ⊢[PRAAx] farNode g M x A := by
  let u := scalarAt g.shiftNumerator x
  let v := scalarAt g.shiftDenominator x
  let b := nodeDen g x
  let m := meshScale g x
  let a := nodeNum g M x
  let F := fact (scalarAt g.source.horizon x)
  let A0 := b*m
  let G := fractionalLog a b m F
  let L := monus (S (pw two k*A0) F) (S A0 F)
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have hm : Γ ⊢[PRAAx] le one m :=
    (dyadic_mesh_factor (scalarAt g.logClock x) (scalarAt g.gridClock x) hs.andE₁).andE₁
  have doublings : Γ ⊢[PRAAx] le (k*F) (two*L+two*(pw two k*A0)) :=
    harmonic_doublings A0 F k (positive_product _ _ hb hm)
  have inside : Γ ⊢[PRAAx] le (pw two k*A0) (a*m) :=
    le_congr (mul_assoc _ _ _) (.eqRefl _) (mul_le_mul_right m reach)
  have mono : Γ ⊢[PRAAx] le L G :=
    Order.monus_le_of_le_add (le_trans (S_mono F inside) (Common.le_add_monus _ _))
  have h1 : Γ ⊢[PRAAx] le ((two*A*v+u)*F) (u*k*F) := mul_le_mul_right F count
  have h2 : Γ ⊢[PRAAx] le (u*(k*F)) (u*(two*L+two*(pw two k*A0))) := mul_le_mul_left u doublings
  have h3 : Γ ⊢[PRAAx] le (u*(two*(pw two k*A0))) (u*F) := mul_le_mul_left u large
  have h4 : Γ ⊢[PRAAx] le (u*(two*L)) (u*(two*G)) := mul_le_mul_left u (mul_le_mul_left two mono)
  have left : Γ ⊢[PRAAx] le (two*(A*(v*F))+u*F) (u*(k*F)) := le_congr (by ipra_ring) (by ipra_ring) h1
  have right : Γ ⊢[PRAAx] le (u*(two*L+two*(pw two k*A0))) (two*(u*G)+u*F) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ h4 h3)
  have doubled : Γ ⊢[PRAAx] le (two*(A*(v*F))) (two*(u*G)) :=
    le_of_add_le_add_right (le_trans left (le_trans h2 right))
  exact Common.mul_cancel_le Common.one_le_two doubled

#print axioms harmonic_doublings
#print axioms far_node_of_doublings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualLaplaceFarNode
