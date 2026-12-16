import IPRADerivations.Algebra.DividedPowers.WeightedLeadingScalar
import IPRADerivations.Algebra.DividedPowers.TranslatedInertData

/-! # The action of an inert prime on its own weighted packet

The inert criterion works in the weighted packet `X^D = p·u` with
`D = inertDegree p`, `u = −1/b` modulo `p^(d+d)`, where `b` is the scalar of
the coefficient at `p²` of multiplication by `p`, and asks for
`scalarCurveAction … b f` together with `b` nonzero modulo `p`.

Here `b` is defined before the packet: it is the constant coordinate of the
coefficient at `p²` of the multiplication series of `p` over the truncated
polynomial algebra `(p, D, 0, 0)`, at the reduction of the parameter. The
packet is then the weighted packet with `u = −1/b`. If its extension with
split coefficient maps carries a square root `α` of `−δ` acting on the
translated coordinate, with `x² + δ` rootless modulo `p`, then `b` is nonzero
modulo `p` and multiplication by `p` is a scalar curve action with scalar `b`
(`inert_weighted_action`), for every length `d ≥ 2p² + 2p`. No hypothesis on
`b` is assumed.

The length restriction belongs to the hypothesis, not to the conclusion. The
vanishing below `p²` of the reduced series is a statement about the truncated
polynomial algebra and the reduction of the parameter alone, and the rows up
to `p²` of the series do not depend on its length (`scalar_action_rows`,
`scalar_vanish_length`). So from that vanishing at one length `e ≥ 2p² + 2p`
the scalar curve action follows at every length `d ≥ 1` and its precision
`p^(d+d)` (`weighted_action_of_vanish`, `inert_action_at_length`). The
vanishing at a long length is the second part of `weighted_leading_scalar`
(`weighted_reduced_vanish`), at any precision above that length and for any
parameter with the same reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot weightedRoot weighted_root_lt weighted_root_low)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (base_divides_power)
open ModularArithmetic (primePowerInverse)
open ExponentialScales (inertDegree inert_degree inert_square)
open Primes (prime)
open Coefficients CoordinateCoefficients PackedMonicCoefficients MonicCoefficients
open TableRing
open OrdinaryRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_at)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The scalar of the coefficient at `p²` of multiplication by `p`, read in the truncated
polynomial algebra of width `D` over the prime field at the reduction of the parameter `a`. -/
def inertLeadingScalar (p D a : PTm n) :=
  entry (entry (scalarAction p D zero zero (p * p) (inst2 projectBody a (pairT p D)) p) (p * p)) zero

/-- Multiplication by an inert prime on the weighted packet whose unit is `−1/b`, `b` the leading
scalar: a scalar curve action with scalar `b`, and `b` is nonzero modulo `p`. -/
theorem inert_weighted_action (φ ψ : PTm 2) (p d S a J r s x y δ α g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) (big : Γ ⊢[PRAAx] lt two p)
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (hd : Γ ⊢[PRAAx] le (p * p + p * p + p + p) d)
    (split :
      let D := inertDegree p
      let b := inertLeadingScalar p D a
      let q := pw p (d + d)
      let R := weightedRoot q p (pred q * primePowerInverse p (d + d) b)
      Γ ⊢[PRAAx] splitCoeffMap φ ψ q D R S J r s x y)
    (hα : let q := pw p (d + d)
      Γ ⊢[PRAAx] coeffMul q J r s (coeffUnit q J r s) α ≐ α)
    (sqα : let q := pw p (d + d)
      Γ ⊢[PRAAx] coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s δ))
    (sym : let q := pw p (d + d)
      let Y := translatedCoordinate p (d + d) J r s d (inst2 φ a x)
      Γ ⊢[PRAAx] jetRescale q J r s (succ d) α Y ≐ evalJet q J r s d (succ d) Y g) :
    let D := inertDegree p
    let b := inertLeadingScalar p D a
    let q := pw p (d + d)
    let R := weightedRoot q p (pred q * primePowerInverse p (d + d) b)
    Γ ⊢[PRAAx] neg (rem b p ≐ zero) ⋏
      scalarCurveAction p (d + d) D D R S d a (coeffScalar q D R S p) b (scalarAction q D R S d a p) := by
  intro D b q R
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have p2 : Γ ⊢[PRAAx] le one (p * p) := Common.one_le_mul _ _ pos pos
  have hd1 : Γ ⊢[PRAAx] le one d :=
    le_trans p2 (le_trans (le_trans (le_trans (le_add_right (p * p) (p * p)) (le_add_right _ p))
      (le_add_right _ p)) hd)
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd1 (le_add_right d d)
  have hdk : Γ ⊢[PRAAx] lt d (d + d) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl d) hd1)
  have hD : Γ ⊢[PRAAx] le two D := inert_degree p h2
  exact weighted_curve_action φ ψ p (d + d) D S _ J r s x y d a δ α g hp odd big miss hk hD
    split.andE₁ split.andE₂.andE₁ hd hdk split.andE₂.andE₂.andE₁ split.andE₂.andE₂.andE₂.andE₁
    split.andE₂.andE₂.andE₂.andE₂ hα sqα sym

omit [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
/-- Rows up to `e` of a multiplication series do not depend on its length. -/
theorem scalar_action_rows (q F R S N M a m e i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (heN : Γ ⊢[PRAAx] le e N) (heM : Γ ⊢[PRAAx] le e M) (hi : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] entry (scalarAction q F R S N a m) i ≐ entry (scalarAction q F R S M a m) i := by
  let cN : TableContext Γ := ⟨q,F,R,S,N,hq,hF,hR⟩
  let cM : TableContext Γ := ⟨q,F,R,S,M,hq,hF,hR⟩
  have rN := scalar_action_prefix cN a m e heN
  have rM := scalar_action_prefix cM a m e heM
  dsimp only [cN,cM] at rN rM
  exact (same_through_at rN hi).eqTrans (same_through_at rM hi).eqSymm

omit [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
/-- Vanishing below `i` at one length gives it at every length, both at least `i`. -/
theorem scalar_vanish_length (q F R S N M a m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] le i N) (hM : Γ ⊢[PRAAx] le i M)
    (van : Γ ⊢[PRAAx] jetVanish q F (succ N) (scalarAction q F R S N a m) i) :
    Γ ⊢[PRAAx] jetVanish q F (succ M) (scalarAction q F R S M a m) i := by
  unfold jetVanish
  ipra_enter [hj,hlt] with [hq,hF,hR,hN,hM,van] using [subst_jetVanish,subst_entry,subst_coeffZero,
    subst_scalarAction,pw]
  ipra_scope j sh Δ shifting [q,F,R,S,N,M,a,m,i]
  have hji := le_of_lt hlt
  exact (scalar_action_rows q' F' R' S' M' N' a' m' i' j hq hF hR hM hN hji).eqTrans
    (jet_vanish_at _ _ _ _ _ j van (Common.lt_succ_of_le (le_trans hji hN)) hlt)

/-- The reduced vanishing below `p²` at a long length, from the action of the speed over an
extension of a weighted packet. -/
theorem weighted_reduced_vanish (f g : PTm 2) (p k D S u J r s x y d a δ α G : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) (big : Γ ⊢[PRAAx] lt two p)
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le two D)
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hd : Γ ⊢[PRAAx] le (p * p + p * p + p + p) d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hom : Γ ⊢[PRAAx] coeffHom f (pw p k) D (weightedRoot (pw p k) p u) S (pw p k) J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g (pw p k) D x y)
    (scal : Γ ⊢[PRAAx] homNatScale g (pw p k) J (pw p k) D y)
    (αfix : Γ ⊢[PRAAx] coeffMul (pw p k) J r s (coeffUnit (pw p k) J r s) α ≐ α)
    (sq : Γ ⊢[PRAAx] coeffMul (pw p k) J r s α α ≐
      coeffScale (pw p k) J (pred (pw p k)) (coeffScalar (pw p k) J r s δ))
    (real : Γ ⊢[PRAAx] jetRescale (pw p k) J r s (succ d) α
        (translatedCoordinate p k J r s d (inst2 f a x)) ≐
      evalJet (pw p k) J r s d (succ d) (translatedCoordinate p k J r s d (inst2 f a x)) G) :
    Γ ⊢[PRAAx] jetVanish p D (succ d)
      (scalarAction p D zero zero d (inst2 projectBody a (pairT p D)) p) (p * p) :=
  (weighted_leading_scalar f g p k D S u J r s x y d a δ α G hp odd big miss hk hD hJ hr hd hdk
    hom ret scal αfix sq real).andE₂.andE₁

/-- From the vanishing below `p²` of the reduced series at one length `e ≥ 2p² + 2p`: the
projected curve action on the weighted packet at every length and precision. -/
theorem weighted_action_of_vanish (p k D S u d e a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le two D) (hd : Γ ⊢[PRAAx] le one d)
    (he : Γ ⊢[PRAAx] le (p * p + p * p + p + p) e)
    (van : Γ ⊢[PRAAx] jetVanish p D (succ e)
      (scalarAction p D zero zero e (inst2 projectBody a (pairT p D)) p) (p * p)) :
    let q := pw p k
    let R := weightedRoot q p u
    let c := inertLeadingScalar p D a
    Γ ⊢[PRAAx] neg (rem c p ≐ zero) ⋏
      projectedCurveAction p k D (inertDegree p) D R S zero zero d a (coeffScalar q D R S p) c
        (scalarAction q D R S d a p) := by
  intro q R c
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hq : Γ ⊢[PRAAx] le two q := le_trans h2 (le_base_pw hk)
  have qpos := le_trans Common.one_le_two hq
  have dvdq := base_divides_power p k h2 hk
  have hD1 := le_trans Common.one_le_two hD
  have hR : Γ ⊢[PRAAx] lt R (pw q D) := weighted_root_lt q p D u qpos hD1
  have hU0 : Γ ⊢[PRAAx] lt zero (pw p D) := pw_one_le pos D
  have homD : Γ ⊢[PRAAx] coeffHom projectBody q D R S p D zero zero (pairT p D) :=
    projection_hom p q D D R S zero h2 hq dvdq hD1 (le_refl D) hR (weighted_root_low q p D u pos qpos dvdq)
  have hm : Γ ⊢[PRAAx] le D (pw p D) := le_trans (le_of_lt (lt_pw_two_self D)) (pw_le_pw D h2)
  have nilY := weighted_generator_nilpotent p q D D S u zero zero (pw p D) h2 hq dvdq hD hD1 (le_refl D)
    hU0 homD hm
  have lead := prime_leading_scalar p D zero (inst2 projectBody a (pairT p D)) e D hp odd hD hU0 he nilY van
  have hpe : Γ ⊢[PRAAx] le (p * p) e :=
    le_trans (le_trans (le_trans (le_add_right (p * p) (p * p)) (le_add_right _ p)) (le_add_right _ p)) he
  have hI := inert_square p hp
  let c0 : TableContext Γ := ⟨q,D,R,S,d,hq,hD1,hR⟩
  let tD : TableContext Γ := ⟨p,D,zero,zero,d,h2,hD1,hU0⟩
  have eq := scalar_action_map c0 tD projectBody (pairT p D) a p homD
  dsimp only [c0,tD] at eq
  -- under the guard `p² < d + 1`
  have guard : lt (succ (inertDegree p)) (succ d) :: Γ ⊢[PRAAx] le (p * p) d :=
    Common.le_of_lt_succ (lt_congr hI.wk (.eqRefl _) Prf.hyp0)
  have vand : lt (succ (inertDegree p)) (succ d) :: Γ ⊢[PRAAx]
      jetVanish p D (succ d) (scalarAction p D zero zero d (inst2 projectBody a (pairT p D)) p) (p * p) :=
    scalar_vanish_length p D zero zero e d (inst2 projectBody a (pairT p D)) p (p * p) h2.wk hD1.wk hU0.wk hpe.wk guard van.wk
  have leadd : lt (succ (inertDegree p)) (succ d) :: Γ ⊢[PRAAx]
      entry (scalarAction p D zero zero d (inst2 projectBody a (pairT p D)) p) (p * p) ≐ coeffScalar p D zero zero c :=
    (scalar_action_rows p D zero zero d e (inst2 projectBody a (pairT p D)) p (p * p) (p * p) h2.wk hD1.wk hU0.wk guard hpe.wk
      (le_refl _)).eqTrans lead.andE₂.wk
  have van' := jet_vanish_index p D (succ d) _ (p * p) (succ (inertDegree p)) hI.wk.eqSymm vand
  have lead' : lt (succ (inertDegree p)) (succ d) :: Γ ⊢[PRAAx]
      entry (scalarAction p D zero zero d (inst2 projectBody a (pairT p D)) p) (succ (inertDegree p)) ≐ coeffScalar p D zero zero c :=
    (entry_congr (.eqRefl _) hI.wk).eqTrans leadd
  have eqw := eq.wk (ψ := lt (succ (inertDegree p)) (succ d))
  have rows : lt (succ (inertDegree p)) (succ d) :: Γ ⊢[PRAAx]
      jetVanish p D (succ d) (projectJet p D (succ d) (scalarAction q D R S d a p))
        (succ (inertDegree p)) ⋏
      entry (projectJet p D (succ d) (scalarAction q D R S d a p)) (succ (inertDegree p)) ≐
        coeffScalar p D zero zero c := by
    have both := Prf.andI van' lead'
    ipra_rw [← eqw] at both using [subst_jetVanish,subst_entry]
    exact both
  exact .andI (nonzero_of_square_one p c pos lead.andE₁)
    (.andI (translated_scalar_action p k D R S d a p hp hq hD1 hR hd pos) (.impI rows))

/-- The scalar curve action of an inert prime at every length `d ≥ 1`, from the vanishing below
`p²` of the reduced series at one length `e ≥ 2p² + 2p`. -/
theorem inert_action_at_length (p d e S a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) (hd : Γ ⊢[PRAAx] le one d)
    (he : Γ ⊢[PRAAx] le (p * p + p * p + p + p) e)
    (van : let D := inertDegree p
      Γ ⊢[PRAAx] jetVanish p D (succ e)
        (scalarAction p D zero zero e (inst2 projectBody a (pairT p D)) p) (p * p)) :
    let D := inertDegree p
    let b := inertLeadingScalar p D a
    let q := pw p (d + d)
    let R := weightedRoot q p (pred q * primePowerInverse p (d + d) b)
    Γ ⊢[PRAAx] neg (rem b p ≐ zero) ⋏
      scalarCurveAction p (d + d) D D R S d a (coeffScalar q D R S p) b (scalarAction q D R S d a p) :=
  weighted_action_of_vanish p (d + d) (inertDegree p) S _ d e a hp odd (le_trans hd (le_add_right d d))
    (inert_degree p hp.andE₁) hd he van

#print axioms inert_weighted_action
#print axioms scalar_action_rows
#print axioms scalar_vanish_length
#print axioms weighted_reduced_vanish
#print axioms weighted_action_of_vanish
#print axioms inert_action_at_length

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
