import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.GeometricPrimeWeightedRecurrence
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicUpper

/-! Assemble the two signed columns of the centered prime remainder
on the geometric grid. The prime kernel, linear logarithm and constant
share one denominator throughout the exact finite transform. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeMoment

open_ipra
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderGeometricHinge
  (primeRemainderHinge lastCutoff momentNumerator negativeTransform positiveTransform full_geometric_prime_transform)
open SignedGammaGeometricWeights (geometricGrid)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The slope is the chosen finite observation of `log(((S+1)/S)^(a^3))`
on the common logarithm and center denominator. The direction of the
center is represented by two natural numerators on that denominator. -/
structure Data where
  grid : Grid
  horizon : PTm 1
  arithmetic : SmoothingData
  logSlope : PTm 1
  centerPos : PTm 1
  centerNeg : PTm 1

private def kBody (data : Data) : PTm 2 :=
  pw (var 0) (scalarAt data.grid.order (var 1))*(geometricGrid data.grid data.horizon).weight

private def lBody (data : Data) : PTm 2 := var 0*kBody data

private def hData (data : Data) : SmoothingData :=
  { data.arithmetic with cutoff := lastCutoff data.grid data.horizon }

private def hFamily (data : Data) := primeRemainderHinge data.grid data.horizon (hData data)

private def horizon (data : Data) (x : PTm n) := scalarAt data.horizon x
private def cap (data : Data) (x : PTm n) := scalarAt (lastCutoff data.grid data.horizon) x
private def totient (data : Data) (x : PTm n) := phi (scalarAt data.arithmetic.modulus x)

private def common (data : Data) (x : PTm n) : PTm n :=
  let h := PrimeRemainderGeometricHinge.primeHinge data.grid data.horizon zero
  fact (cap data x)*pw (scalarAt h.largeBase x) (horizon data x)

private def momentScale (data : Data) (x : PTm n) : PTm n :=
  let k := scalarAt data.grid.order x
  pw (scalarAt data.grid.scale x) k*pw (scalarAt data.grid.denominator x) k

private def constantMoment (data : Data) (x : PTm n) :=
  ap2 (sumF (kBody data)) (horizon data x) x

private def linearMoment (data : Data) (x : PTm n) :=
  ap2 (sumF (lBody data)) (horizon data x) x

private def centerCredit (data : Data) (x : PTm n) : PTm n :=
  common data x*totient data x*scalarAt data.centerNeg x*constantMoment data x

private def centerCharge (data : Data) (x : PTm n) : PTm n :=
  common data x*(scalarAt data.logSlope x*linearMoment data x+
    totient data x*scalarAt data.centerPos x*constantMoment data x)

/-- The positive part of the cleared centered moment. -/
def positiveMoment (data : Data) (x : PTm n) : PTm n :=
  let N := horizon data x
  let K := succ (cap data x)
  momentScale data x*(totient data x*momentNumerator (hFamily data) N K x+centerCredit data x)

/-- The logarithmic and center charges in the cleared centered moment. -/
def negativeMoment (data : Data) (x : PTm n) : PTm n :=
  momentScale data x*centerCharge data x

/-- The positive transformed suffix terms and the negative part of the center. -/
def transformedPos (data : Data) (x : PTm n) : PTm n :=
  momentScale data x*(totient data x*ap2 (sumF (positiveTransform (hFamily data))) (succ (cap data x)) x+
    centerCredit data x)

/-- The negative transformed suffix terms and both centered charges. -/
def transformedNeg (data : Data) (x : PTm n) : PTm n :=
  momentScale data x*(totient data x*ap2 (sumF (negativeTransform (hFamily data))) (succ (cap data x)) x+
    centerCharge data x)

/-- The two centered differences agree exactly in the natural-number
representation at their cleared denominator. -/
theorem centered_moment_transform (data : Data) (x : PTm n) :
    Γ ⊢[PRAAx] positiveMoment data x+transformedNeg data x ≐ transformedPos data x+negativeMoment data x := by
  let h := hFamily data
  let N := horizon data x
  let K := succ (cap data x)
  let T := totient data x
  let A := momentScale data x
  let P := momentNumerator h N K x
  let L := ap2 (sumF (negativeTransform h)) K x
  let R := ap2 (sumF (positiveTransform h)) K x
  let F := centerCredit data x
  let C := centerCharge data x
  have transform : Γ ⊢[PRAAx] P+L ≐ R :=
    full_geometric_prime_transform data.grid data.horizon data.arithmetic x
  change Γ ⊢[PRAAx] A*(T*P+F)+A*(T*L+C) ≐ A*(T*R+F)+A*C
  have packed : Γ ⊢[PRAAx] A*(T*P+F)+A*(T*L+C) ≐ A*(T*(P+L)+F)+A*C := by ipra_ring
  exact packed.eqTrans (congrAdd (congrMul (.eqRefl _) (congrAdd (congrMul (.eqRefl _) transform) (.eqRefl _)))
    (.eqRefl _))

/-- Upper and lower bounds on the transformed signed moment transfer to
the two original centered columns at the same natural-number allowance. -/
theorem centered_bounds_of_transform (data : Data) (x B C : PTm n)
    (upper : Γ ⊢[PRAAx] le (transformedPos data x) (transformedNeg data x+B))
    (lower : Γ ⊢[PRAAx] le (transformedNeg data x) (transformedPos data x+C)) :
    Γ ⊢[PRAAx] le (positiveMoment data x) (negativeMoment data x+B) ⋏
      le (negativeMoment data x) (positiveMoment data x+C) := by
  let p := positiveMoment data x
  let m := negativeMoment data x
  let P := transformedPos data x
  let M := transformedNeg data x
  have e : Γ ⊢[PRAAx] p+M ≐ P+m := centered_moment_transform data x
  refine .andI ?_ ?_
  · exact le_of_add_le_add_right (c := M)
      (le_congr e.eqSymm (by ipra_ring) (add_le_add_right m upper))
  · have rev : Γ ⊢[PRAAx] M+p ≐ m+P :=
      (add_comm _ _).eqTrans (e.eqTrans (add_comm _ _))
    exact le_of_add_le_add_right (c := P)
      (le_congr rev (by ipra_ring) (add_le_add_right p lower))

open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper (block_lower block_up)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (dvd_fact)

/-- The harmonic logarithm increment for one step of the geometric
cutoff, using the same denominator as the prime weights and the center. -/
def harmonicSlope (a s M L : PTm n) : PTm n :=
  pw a (num 3)*monus (S (M*succ s) (fact L)) (S (M*s) (fact L))

/-- At every admissible harmonic mesh the log slope is enclosed
between `a^3/(s+1)` and `a^3/s`, with its denominator cleared. -/
theorem harmonic_slope_bounds (a s M L : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M*succ s) L) :
    Γ ⊢[PRAAx] le (pw a (num 3)*fact L) (succ s*harmonicSlope a s M L) ⋏
      le (s*harmonicSlope a s M L) (pw a (num 3)*fact L) := by
  let F := fact L
  let lo := M*s
  let hi := M*succ s
  let d := monus (S hi F) (S lo F)
  let A := pw a (num 3)
  have extend : Γ ⊢[PRAAx] lo+M ≐ hi := by unfold lo hi; ipra_ring
  have range : Γ ⊢[PRAAx] le lo hi :=
    le_congr (.eqRefl _) extend (le_add_right lo M)
  have diff : Γ ⊢[PRAAx] S lo F+d ≐ S hi F :=
    (eq_add_of_le (S_mono F range)).eqSymm
  have length : Γ ⊢[PRAAx] monus hi lo ≐ M := Common.monus_of_eq extend.eqSymm
  have below : Γ ⊢[PRAAx] le (M*quo F hi) d := by
    have h := block_lower F range
    have h' := le_congr (congrAdd (congrMul length (.eqRefl _)) (.eqRefl _))
      (diff.eqSymm.eqTrans (add_comm _ _)) h
    exact le_of_add_le_add_right h'
  have hiPos := Common.one_le_mul M (succ s) hM (Common.one_le_succ s)
  have hsucc : Γ ⊢[PRAAx] hi ≐ succ (pred hi) := Common.pos_of_one_le hiPos
  have hd : Γ ⊢[PRAAx] le (succ (pred hi)) L := le_congr hsucc (.eqRefl _) hL
  have exactRecip : Γ ⊢[PRAAx] hi*quo F hi ≐ F :=
    (congrMul hsucc (congrAp2 quoF (.eqRefl _) hsucc)).eqTrans (eq_of_dvd (dvd_fact hd)).eqSymm
  have size : Γ ⊢[PRAAx] le F (succ s*d) :=
    le_congr ((by unfold hi; ipra_ring : Γ ⊢[PRAAx] succ s*(M*quo F hi) ≐ hi*quo F hi).eqTrans
       exactRecip) (.eqRefl _) (mul_le_mul_left (succ s) below)
  have above : Γ ⊢[PRAAx] le d (M*quo F (succ lo)) := by
    have h := le_congr ((congrAp2 (sumF LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.hB)
      extend (.eqRefl F)).eqTrans diff.eqSymm) (.eqRefl _) (block_up M F lo)
    exact le_of_add_le_add_right (le_congr (add_comm _ _) (add_comm _ _) h)
  have ceiling : Γ ⊢[PRAAx] le (s*d) F := by
    have term : Γ ⊢[PRAAx] le (lo*quo F (succ lo)) F := le_trans (mul_le_mul_right (quo F (succ lo)) (le_succ_self lo))
      (Division.mul_quo_le (.eqRefl (succ lo)))
    exact le_trans (mul_le_mul_left s above) (le_congr (by unfold lo; ipra_ring) (.eqRefl _) term)
  exact .andI
    (le_congr (.eqRefl _) (by dsimp only [A,d,lo,hi,F,harmonicSlope]; ipra_ring) (mul_le_mul_left A size))
    (le_congr (by dsimp only [A,d,lo,hi,F,harmonicSlope]; ipra_ring) (.eqRefl _) (mul_le_mul_left A ceiling))

/-- Build the slope of the actual finite moment from the harmonic mesh
used by its prime coefficients, with the same sampled center. -/
def withHarmonicSlope (data : Data) : Data :=
  let slope := harmonicSlope data.grid.scale data.grid.denominator data.arithmetic.mesh data.arithmetic.horizon
  { data with logSlope := slope }

/-- The harmonic slope stored by the moment program has the enclosure
for each input at the same coefficient mesh. -/
theorem stored_harmonic_slope_bounds (data : Data) (x : PTm n)
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*succ (scalarAt data.grid.denominator x))
      (scalarAt data.arithmetic.horizon x)) :
    let s := scalarAt data.grid.denominator x
    let A := pw (scalarAt data.grid.scale x) (num 3)
    let F := fact (scalarAt data.arithmetic.horizon x)
    let v := scalarAt (withHarmonicSlope data).logSlope x
    Γ ⊢[PRAAx] le (A*F) (succ s*v) ⋏ le (s*v) (A*F) := by
  intro s A F v
  have value : v = harmonicSlope (scalarAt data.grid.scale x) s (scalarAt data.arithmetic.mesh x)
      (scalarAt data.arithmetic.horizon x) := by
    simp only [v,s,withHarmonicSlope,harmonicSlope,scalarAt,PTm.subst_mul,PTm.subst_monus,subst_ap2,
      PTm.subst_num,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  rw [value]
  exact harmonic_slope_bounds _ s _ _ hM hL

open GeometricPrimeWeightedRecurrence (gapAt terminalAt weightedChargeBody prime_remainder_weighted_recurrence)

/-- The comparison column formed from the first occupied rows, the
lower moments, and the original logarithm and center charges. -/
def recurrenceColumn (positive : Bool) (data : Data) (x : PTm n) : PTm n :=
  let g (s : Bool) := gapAt s data.grid data.horizon zero x
  let c := ap2 (sumF (weightedChargeBody positive data.grid data.horizon (hData data))) (succ (cap data x)) x
  let offset := if positive then centerCredit data x else centerCharge data x
  momentScale data x*(totient data x*g (!positive)*c+g true*g false*offset)

/-- The two-sided weighted recurrence transports to the original
centered moment, with the original total arithmetic error scaled
by the moment denominator and the totient. -/
theorem centered_weighted_recurrence (data : Data) (x P : PTm n)
    (budget : Γ ⊢[PRAAx] le (P*(fact (succ (scalarAt data.grid.order x))*
      pw (succ (scalarAt data.grid.denominator x)) (succ (succ (scalarAt data.grid.order x)))))
      (horizon data x))
    (hN : Γ ⊢[PRAAx] le one (cap data x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*cap data x) (scalarAt data.arithmetic.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*pw two (two*(two*cap data x)))
      (scalarAt data.arithmetic.horizon x)) :
    let K := cap data x
    let M := scalarAt data.arithmetic.mesh x
    let F := fact (scalarAt data.arithmetic.horizon x)
    let g (s : Bool) := gapAt s data.grid data.horizon zero x
    let T := terminalAt data.grid data.horizon zero x
    let C := two*fact K*(PrimeRemainderHarmonicBound.logNum M F K+num 4*F)
    let L := P*(g true*g false*positiveMoment data x+recurrenceColumn false data x)
    let R := P*(g true*g false*negativeMoment data x+recurrenceColumn true data x)
    let pay (s : Bool) := (momentScale data x*totient data x)*((g s*T)*C)
    Γ ⊢[PRAAx] le L (R+pay true) ⋏ le R (L+pay false) := by
  intro K M F g T C L R pay
  let W := momentNumerator (hFamily data) (horizon data x) (succ K) x
  let c (s : Bool) := ap2 (sumF (weightedChargeBody s data.grid data.horizon (hData data))) (succ K) x
  let J := momentScale data x*totient data x
  let Z := P*momentScale data x*(g true*g false)*(centerCredit data x+centerCharge data x)
  let l := P*(g true*g false*W+g true*c false)
  let r := P*(g false*c true)
  have e : Γ ⊢[PRAAx] le l (r+(g true*T)*C) ⋏ le r (l+(g false*T)*C) :=
    prime_remainder_weighted_recurrence data.grid data.horizon (hData data) x P budget hN hM hL hCheb
  have lEq : Γ ⊢[PRAAx] J*l+Z ≐ L := by
    dsimp only [J,l,Z,L,positiveMoment,recurrenceColumn,W,c,K]
    simp only [g,Bool.not_false,Bool.false_eq_true,if_false]
    ipra_ring
  have rEq : Γ ⊢[PRAAx] J*r+Z ≐ R := by
    dsimp only [J,r,Z,R,negativeMoment,recurrenceColumn,c,K]
    simp only [g,Bool.not_true,if_true]
    ipra_ring
  have append {u U : PTm n} (s : Bool) (same : Γ ⊢[PRAAx] J*u+Z ≐ U) :
      Γ ⊢[PRAAx] J*(u+(g s*T)*C)+Z ≐ U+pay s :=
    (congrAdd (mul_add _ _ _) (.eqRefl _)).eqTrans
      ((add_right_comm _ _ _).eqTrans (congrAdd same (.eqRefl _)))
  exact .andI (le_congr lEq (append true rEq) (add_le_add_right Z (mul_le_mul_left J e.andE₁)))
    (le_congr rEq (append false lEq) (add_le_add_right Z (mul_le_mul_left J e.andE₂)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeMoment
