import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeWindowWeight
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeLogarithmTable
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowIntegerSmoothing
import IPRADerivations.Core.SumTactics

/-! # One progression at two integer cutoffs on a common mesh

Keep the source twist and modulus fixed. The exponents are natural numbers
supported on primes, and their weighted logarithm sum is a lower bound
for the scaled increase in the smoothed prime numerator. This comparison
uses the original harmonic logarithms, before any estimate of mesh error. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowMultiplicity

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open FactorVector (subst_isP)
open PrimeRemainderHarmonicBound (SmoothingData logNum smoothedBody smoothedNumerator
  smoothed_body_formula twistedResidue twisted_residue_le_two)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_value smoothed_body_at_cutoff)
open ReciprocalWindow (width subst_width width_le prime_difference)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalHarmonicProduct (amount body body_at mass)
open Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The prime table reads one twist, modulus and pair of cutoffs. -/
def args (d q X Y : PTm n) := pairT (pairT d q) (pairT X Y)

def multiplicity (d q X Y j : PTm n) :=
  phi q*isP j*twistedResidue d q j*width X Y j

ipra_subst args
ipra_subst multiplicity [phi,subst_isP,twistedResidue,subst_width,subst_eqb,subst_inst2,
  subst_ap2,PTm.subst_mul,PTm.subst_monus,PTm.subst_add,PTm.subst_succ,PTm.subst_zero]

def exponents : PTm 2 :=
  multiplicity (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

theorem exponents_at (d q X Y j : PTm n) :
    Γ ⊢[PRAAx] inst2 exponents j (args d q X Y) ≐ phi q*isP j*twistedResidue d q j*width X Y j := by
  have l := fst_pair (Γ := Γ) (pairT d q) (pairT X Y)
  have r := snd_pair (Γ := Γ) (pairT d q) (pairT X Y)
  change Γ ⊢[PRAAx] Syn.subst ![j,args d q X Y] exponents ≐ multiplicity d q X Y j
  ipra_congr_app multiplicity [l.fstE,l.sndE,r.fstE,r.sndE,.eqRefl j]
    using [exponents,args,subst_multiplicity]

/-- The total exponent controls how much it costs to approximate the logarithms. -/
theorem mass_le (d q X Y : PTm n) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (mass exponents (succ Y) (args d q X Y)) (two*phi q*(succ Y*succ Y)) := by
  have cap := sum_le_uniform_bound (Γ := Γ) exponents (N := succ Y)
    (x := args d q X Y) (L := phi q*one*two*succ Y) (by
      ipra_enter [_hj] with [hx] using [subst_args,phi,subst_ap2,PTm.subst_mul,
        one,two,PTm.subst_succ,PTm.subst_zero]
      let j : PTm (n+1) := var 0
      let u := Syn.shift d
      let v := Syn.shift q
      let T := Syn.shift Y
      refine le_congr (exponents_at u v (Syn.shift X) T j).eqSymm (.eqRefl _) ?_
      exact Common.mul_le_mul
        (Common.mul_le_mul (mul_le_mul_left (phi v) (PiTheta.isP_le_one j)) (twisted_residue_le_two u v j))
        (le_trans (width_le _ T j hx) (le_succ_self T)))
  exact le_congr (.eqRefl _) (by ipra_ring) cap

/-- Each row pays its own multiple of the harmonic logarithm, including
when the summation index exceeds the original cutoff. -/
theorem smoothed_row (data : SmoothingData) (x Y j : PTm n)
    (hx : Γ ⊢[PRAAx] le one (scalarAt data.cutoff x))
    (hxy : Γ ⊢[PRAAx] le (scalarAt data.cutoff x) Y)
    (hjy : Γ ⊢[PRAAx] le j Y) :
    let X := scalarAt data.cutoff x
    let d := scalarAt data.twist x
    let q := scalarAt data.modulus x
    let M := scalarAt data.mesh x
    let L := scalarAt data.horizon x
    let z := pairT (args d q X Y) (pairT M L)
    Γ ⊢[PRAAx] le (fact X*fact Y*inst2 (body exponents) j z +
      phi q*Y*fact Y*inst2 (smoothedBody data) j x)
      (phi q*X*fact X*inst2 (smoothedBody (atCutoff data)) j (pairT Y x)) := by
  intro X d q M L z
  have read := (body_at (Γ := Γ) exponents M L j (args d q X Y)).eqTrans
    (congrMul (exponents_at d q X Y j) (.eqRefl (logNum M (fact L) j)))
  rw [smoothed_body_formula data j x]
  exact le_congr (congrAdd (congrMul (.eqRefl _) read.eqSymm) (.eqRefl _))
    (congrMul (.eqRefl _) (smoothed_body_at_cutoff data Y j x).eqSymm)
    (prime_difference X Y j M (fact L) (phi q) (twistedResidue d q j) hx hxy hjy)

/-- Let `P(Z)` be the original smoothed numerator at `Z`. The prime table
satisfies `amount ≤ φ(q) X Y (P(Y)/(Y Y!) − P(X)/(X X!))`. All factors
are cleared inside the object theory. -/
theorem smoothed_difference (data : SmoothingData) (x Y : PTm n)
    (hx : Γ ⊢[PRAAx] le one (scalarAt data.cutoff x))
    (hxy : Γ ⊢[PRAAx] le (scalarAt data.cutoff x) Y) :
    let X := scalarAt data.cutoff x
    let d := scalarAt data.twist x
    let q := scalarAt data.modulus x
    let M := scalarAt data.mesh x
    let L := scalarAt data.horizon x
    let S := amount exponents M L (succ Y) (args d q X Y)
    Γ ⊢[PRAAx] le (fact X*fact Y*S + phi q*Y*fact Y*smoothedNumerator data x)
      (phi q*X*fact X*smoothedNumerator (atCutoff data) (pairT Y x)) := by
  intro X d q M L S
  have near := le_of_eq_add (PiTheta.split_at (g := smoothedBody data) x hxy)
  have far : Γ ⊢[PRAAx] smoothedNumerator (atCutoff data) (pairT Y x) ≐
      ap2 (sumF (smoothedBody (atCutoff data))) (succ Y) (pairT Y x) :=
    congrAp2 (sumF _) (congrSucc (at_cutoff_value data Y x)) (.eqRefl _)
  refine le_trans (add_le_add₂ (le_refl (fact X*fact Y*S)) (mul_le_mul_left (phi q*Y*fact Y) near))
    (le_congr (.eqRefl _) (congrMul (.eqRefl _) far.eqSymm) ?_)
  dsimp only [S,amount]
  ipra_sum_lin on (succ Y) [hj] with [hx,hxy] using [X,d,q,M,L,subst_args,subst_scalarAt,
    phi,fact,subst_ap2,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,subst_pairT]
  exact smoothed_row data (Syn.shift x) (Syn.shift Y) (var 0) hx hxy (Common.le_of_lt_succ hj)

#print axioms exponents_at
#print axioms mass_le
#print axioms smoothed_row
#print axioms smoothed_difference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowMultiplicity
