import IPRADerivations.Algebra.DividedPowers.KummerCoordinate
import IPRADerivations.Foundations.NumeralParity
import IPRADerivations.Algebra.DividedPowers.OddMapQuadraticSpeed
import IPRADerivations.Algebra.PolynomialWords.QuadraticNumeral
import IPRADerivations.Algebra.DividedPowers.TangentRealization
import IPRADerivations.Algebra.DividedPowers.MappedSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertModelWeight

/-! # The inert criterion from one realization over the base

Construct the degree-p² map by the Kummer recurrence and use the
horizontal tangent −δ in characteristic zero. After selecting
the sign, take the quadratic root in the translated coefficient ring.
The base realization supplies both the extension coefficients and the
slope used to choose the weight. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime num_odd_of_square)
open Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra.DividedPowers
open DividedPowers.TableRing DividedPowers.OrdinaryRing
open HeckeColengthResidueSums (scalarVector)
open DividedPowers.Cleared (scalarCurveAction)
open DividedPowers.RationalMap
open LeanProofs.IPRA.PTm (num)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree)

open MonicCoefficients (translation_split_linear translationEmbeddingData translatedData
  translatedRelation translatedParameter)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_base_realization {L K : Type*} [CommRing L] [IsDomain L]
    [IsIntegrallyClosed L] [CharZero L] [CommRing K] [IsDomain K]
    {p₀ r₀ : ℕ} [CharP K p₀] {v : L} {V₀ P₀ : Polynomial L}
    (ρ : L →+* K) (kernel : ∀ x, ρ x = 0 → (p₀ : L) ∣ x)
    (symmetry : TangentCoordinate v (-((2*r₀+1 : ℕ) : L)) V₀ P₀ r₀)
    (prime₀ : p₀.Prime) (twoUnit : IsUnit (2 : L))
    (good : IsUnit (v^4 - 64)) (nonsquare : ¬ IsSquare (-((2*r₀+1 : ℕ) : ZMod p₀)))
    (ne : ρ v ≠ 0) (fixed : ((ρ v)^2)^(p₀*p₀) = (ρ v)^2) :
    let p := (num p₀ : PTm n)
    let hp := num_prime (Γ := Γ) prime₀
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
    ∀ (d S a s : PTm n) (hd : Γ ⊢[PRAAx] le one d),
    let δ := num (2*r₀+1)
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let u := pred q * primePowerInverse p k b
    let R := weightedRoot q p u
    let J := two*D
    let r := translatedRelation q p D u δ
    let x := translationEmbeddingData q p D s u δ
    let y := translatedData q D R S δ
    let α := monicRoot p k D s u δ
    let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
    let φ := packedEvalBody
    let ψ := MonicCoefficients.evenRetraction
    let hD := le_trans Common.one_le_two (MonicBasis.inert_degree p hp.andE₁)
    let hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) hD
    let baseCtx : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
    ∀ τ : L →+* Carrier baseCtx, τ v = constantTable baseCtx a →
    ∃ β : PTm n,
    let h := quadraticWeight q D p β
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L b)
    let X := MonicBasis.basis q D one
    let G := WordField.maximal p two (rem δ p)
    let l := rem G p
    let m := coef p G one
    let c := primePowerInverse p one (mixedNorm δ l m)
    let Z := linearSpeed q J r s l m α
    let z := coeffLift p k J r s Z
    ∃ g : PTm n,
    let E := inertCoordinate φ ψ p k D D d a J r s x y l m α g
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      integralTwist p k J r s d two z c
        (jetMap φ (succ d) x (curveSeries p k D R S X d a h)) ⋏
      inertLogResult p d R S V a h (inertLogCoefficient p d R S (L u) a E) := by
  intro p hp
  obtain ⟨r, V, P, degree, first, _⟩ := Kummer.prime_multiplication ρ prime₀ twoUnit good
  have reduced : IsUnit ((ρ v)^4 - 64) := by
    simpa only [map_sub, map_pow, map_ofNat] using good.map ρ
  have odd : Γ ⊢[PRAAx] rem p two ≐ one := num_odd_of_square degree
  have nz : (p₀ : L) ≠ 0 := Nat.cast_ne_zero.mpr prime₀.ne_zero
  have aux := InertTangent.of_nonsquare ρ symmetry prime₀ twoUnit nonsquare
  have miss := PolynomialWords.noRoot_numeral (Γ := Γ) prime₀.pos nonsquare
  obtain ⟨b, hb, action⟩ := inert_model_action ρ kernel first aux prime₀
    degree twoUnit nz reduced ne fixed p hp (.eqRefl _) odd
  refine ⟨b, hb, ?_⟩
  intro d S a s hd δ k q D u R J r x y α hq φ ψ hD hR baseCtx τ base
  have dim := ExponentialScales.inert_degree p hp.andE₁
  have split := (translation_split_linear q p D S u δ s hq dim).andE₁
  let ctx : TableContext Γ := ⟨q,J,r,s,d,hq,split.andE₁,split.andE₂.andE₁⟩
  have hk := le_trans hd (le_add_right d d)
  have unit := noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) miss
  have inv := ModularArithmetic.prime_power_inverse p k δ hp hk unit
  have root := monic_root p k D s u δ hp hk hD odd unit
  have hom := MonicCoefficients.translated_hom q p D S u δ s hq dim
  obtain ⟨b₁, U, Q, W, ids, hv, hp0, slope⟩ :=
    tangent_realization (c := baseCtx) (b := ctx) symmetry hom hd a α (primePowerInverse p k δ)
      (ModularArithmetic.odd_power p k odd) inv root.andE₂ τ base
  have scale := monic_eval_scales q J r s (translatedParameter q p D s u δ) D (table_modulus_pos ctx)
  have cal := normalize_mapped_slope (c := ctx) φ x D δ (primePowerInverse p k δ) b₁ inv scale slope
  have exponent : tableScalar ctx δ = 2 * (r₀ : Carrier ctx) + 1 := by
    rw [table_scalar_num]
    push_cast
    rfl
  refine ⟨coeffScale q D (primePowerInverse p k δ) b₁, ?_⟩
  exact inert_model_weight ids hv hp0 p d S a b s _ δ hp hd odd hb miss
    (action d S a hd τ base) (RingHom.id _) rfl rfl exponent cal

#print axioms inert_base_realization

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
