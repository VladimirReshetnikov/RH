import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAmplitudes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalGaussian

/-! The unweighted even Gaussian mass is the literal theta sum at
modulus one. It supplies the integrated variation budget for the
parity-one weight. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenGaussianMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_power radius_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul canonical qmul_canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power power_zero bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open TwistThetaCandidateReadback (primeCharacter primeThetaBody prime_body_at)
open TwistThetaOrdinaryAmplitudes (plainBody plain_at plain_unit_amplitudes)
open TwistThetaOriginalCoefficients (originalBody originalData original_body_at subst_originalData originalTerm)
open TwistThetaOriginalGaussian (weightF weightData weight_at)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPairExpansion (signedPoint subst_signedPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev evenBody : PTm 2 := originalBody plainBody
def evenData (U V p z : PTm n) : PTm n := originalData U V zero p zero z

ipra_subst evenData [subst_originalData]

def evenValue (A V p z : PTm n) : PTm n :=
  qmul (power (radiusPoint A V) zero) (ap2 weightF p (weightData A V z))

ipra_subst evenValue [subst_ap2, TwistThetaOriginalGaussian.subst_weightData]

/-- The modulus-one Jacobi factor is exactly the Gaussian unit. -/
theorem character_one (a : PTm n) : Γ ⊢[PRAAx] primeCharacter one a ≐ qone := by
  ipra_rcases (JacobiCharacter.one_parts a) as ⟨pos, neg⟩
  have eq : Γ ⊢[PRAAx] primeCharacter one a ≐ signedPoint one zero := by
    unfold primeCharacter
    ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [pos, neg] using [subst_signedPoint]
  exact eq.eqTrans RationalGaussianEmbedding.embed_one

theorem even_at (i U V p z : PTm n) :
    Γ ⊢[PRAAx] inst2 evenBody i (evenData U V p z) ≐ evenValue (succ i*U) V p z := by
  let A := succ i*U
  let w := evenValue A V p z
  have read := original_body_at (Γ := Γ) plainBody i U V zero p zero z
  unfold originalTerm at read
  rw [plain_at] at read
  exact read.eqTrans ((qmul_commutative qone w).eqTrans (qmul_one_right w (qmul_canonical _ _)))

/-- The literal parity-one coefficient is its positive linear factor
times the even Gaussian observation at the same clocks. -/
theorem odd_weight_at (i U V p z : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] inst2 evenBody i (originalData U V one p zero z) ≐
      qmul (radiusPoint (succ i*U) V) (evenValue (succ i*U) V p z) := by
  let A := succ i*U
  let r := radiusPoint A V
  let v := ap2 weightF p (weightData A V z)
  have onePower := (radius_power A V one hV).eqTrans (radius_congr (pw_one A) (pw_one V))
  have row := original_body_at (Γ := Γ) plainBody i U V one p zero z
  unfold originalTerm at row
  rw [plain_at] at row
  have read := (qmul_commutative qone (qmul (power r one) v)).eqTrans
    ((qmul_one_right _ (qmul_canonical _ _)).eqTrans (qmul_congr onePower (.eqRefl v)))
  have right := (qmul_associative r (power r zero) v).eqSymm.eqTrans
    (qmul_congr ((qmul_congr (.eqRefl r) (power_zero r)).eqTrans
      (qmul_one_right r (GaussianRationalHorner.ofGaussian_canonical _ _ hV))) (.eqRefl v))
  exact row.eqTrans (read.eqTrans right.eqSymm)

/-- The even weight sum has an exact native bound 3V/U. -/
theorem even_mass (N U V p z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] bounded (sum evenBody N (evenData U V p z)) (num 3*V) U := by
  have sumRead : Γ ⊢[PRAAx] thetaSum plainBody N one U V zero p zero z ≐ sum evenBody N (evenData U V p z) := by
    unfold thetaSum
    ipra_qsum_congr using [evenData, subst_originalData]
    let sh (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh N) :: Γ.map Fm.shift
    let data := evenData (sh U) (sh V) (sh p) (sh z)
    let w := evenValue (succ i*sh U) (sh V) (sh p) (sh z)
    have row := prime_body_at (Γ := Δ) evenBody one data i
    change Δ ⊢[PRAAx] inst2 (primeThetaBody evenBody) i (pairT one data) ≐ inst2 evenBody i data
    have even : Δ ⊢[PRAAx] inst2 evenBody i data ≐ w := even_at i (sh U) (sh V) (sh p) (sh z)
    exact row.eqTrans ((qmul_congr even (character_one (succ i))).eqTrans
      ((qmul_one_right w (qmul_canonical _ _)).eqTrans even.eqSymm))
  exact bound_congr sumRead (.eqRefl _) (.eqRefl _)
    (TwistThetaOriginBound.theta_origin_bound plainBody N one U V zero p zero z hN hU hV
      (zero_le one) (plain_unit_amplitudes N zero))

#print axioms odd_weight_at
#print axioms even_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenGaussianMass
