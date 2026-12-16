import IPRADerivations.Algebra.DividedPowers.KummerHeightTwo
import IPRADerivations.Algebra.FiniteSeries.DivisibleDescent

/-! # A vanishing row of the reduced multiplication series descends from an extension

Let `f` be a coefficient homomorphism from the packet `(q, D, R, S)`,
`q = p^k`, to an extension `(q, J, r, s)`, with a retraction `g` respecting
natural scaling (the parts of `splitCoeffMap`). For a curve parameter `a` of
the base packet, the multiplication series of `p` over the extension is the
image of the one over the base (`scalar_action_map`), and the reduced series
are their reductions modulo `p`. If row `i` of the reduced series over the
extension vanishes, so does row `i` of the reduced series over the base
(`reduced_row_descent`): the row over the extension is a multiple of `p`
(`divisible_of_project_zero`), so the row over the base is one
(`divisible_descent`), and its reduction is zero (`project_divisible_zero`).
The reductions modulo `p` of the two packets may be any coefficient
homomorphisms given by `projectBody` (`reduced_row_descent_hom`,
`reduced_vanish_descent_hom`), for example the one with relation zero of a
weighted packet.

So the vanishing below `p²` that `projected_prime_square_of_speed` proves in
an extension containing the speed holds in the base packet
(`reduced_vanish_descent`), and with `prime_leading_square` the coefficient at
`p²` of the reduced multiplication series of the base packet squares to one
(`base_leading_square`). The speed lives only in the extension; the conclusion
is about the base. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt subst_residueRelation)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (base_divides_power)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open Primes (prime)
open Coefficients CoordinateCoefficients PackedMonicCoefficients MonicCoefficients
open TableRing
open OrdinaryRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
/-- The rows of a multiplication series are reduced coefficients. -/
theorem scalar_action_entry_reduced (c : TableContext Γ) (a m i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (succ c.N)) :
    Γ ⊢[PRAAx] coeffScale c.q c.F one (entry (scalarAction c.q c.F c.R c.S c.N a m) i) ≐
      entry (scalarAction c.q c.F c.R c.S c.N a m) i := by
  have ue : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S)
      (entry (scalarAction c.q c.F c.R c.S c.N a m) i) ≐ entry (scalarAction c.q c.F c.R c.S c.N a m) i :=
    (jet_act_at c.q c.F c.R c.S (succ c.N) _ _ i hi).eqSymm.eqTrans
      (entry_congr (scalar_action_fixed c a m) (.eqRefl i))
  exact (scalar_right_congr c.q c.F one ue.eqSymm).eqTrans
    ((one_product c.q c.F c.R c.S _ _ (table_modulus_pos c)).eqTrans ue)

omit [MonicCoefficients] [PackedMonicCoefficients] in
/-- A vanishing row of the reduced multiplication series of `p` over an extension is a vanishing
row over the base packet, for any reductions modulo `p` of the two packets. -/
theorem reduced_row_descent_hom (f g : PTm 2) (p q D R S J r s U T V W x y d a i : PTm n)
    (h2 : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (dvdq : Γ ⊢[PRAAx] dvd p q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hU : Γ ⊢[PRAAx] lt U (pw p D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J)) (hV : Γ ⊢[PRAAx] lt V (pw p J))
    (homD : Γ ⊢[PRAAx] coeffHom projectBody q D R S p D U T (pairT p D))
    (homJ : Γ ⊢[PRAAx] coeffHom projectBody q J r s p J V W (pairT p J))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g q D x y)
    (scal : Γ ⊢[PRAAx] homNatScale g q J q D y)
    (hi : Γ ⊢[PRAAx] lt i (succ d))
    (rowJ : Γ ⊢[PRAAx] entry (scalarAction p J V W d
      (inst2 projectBody (inst2 f a x) (pairT p J)) p) i ≐ coeffZero p J) :
    Γ ⊢[PRAAx] entry (scalarAction p D U T d (inst2 projectBody a (pairT p D)) p) i ≐ coeffZero p D := by
  have pos := le_trans Common.one_le_two h2
  have qpos := le_trans Common.one_le_two hq
  let c0 : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
  let c1 : TableContext Γ := ⟨q,J,r,s,d,hq,hJ,hr⟩
  let tD : TableContext Γ := ⟨p,D,U,T,d,h2,hD,hU⟩
  let tJ : TableContext Γ := ⟨p,J,V,W,d,h2,hJ,hV⟩
  let f0 := scalarAction q D R S d a p
  let f1 := scalarAction q J r s d (inst2 f a x) p
  have m01 := scalar_action_map c0 c1 f x a p hom
  have mD := scalar_action_map c0 tD projectBody (pairT p D) a p homD
  have mJ := scalar_action_map c1 tJ projectBody (pairT p J) (inst2 f a x) p homJ
  dsimp only [c0,c1,tD,tJ] at m01 mD mJ
  -- the row over the extension is a multiple of `p`
  have projJ : Γ ⊢[PRAAx] inst2 projectBody (entry f1 i) (pairT p J) ≐ coeffZero p J :=
    (jet_map_at projectBody (succ d) (pairT p J) f1 i hi).eqSymm.eqTrans
      ((entry_congr mJ (.eqRefl i)).eqTrans rowJ)
  have divJ : Γ ⊢[PRAAx] coeffDivisible q J p (entry f1 i) :=
    divisible_of_project_zero p q J (entry f1 i) pos (scalar_action_entry_reduced c1 _ p i hi)
      ((project_body p J _).eqSymm.eqTrans projJ)
  -- it is the image of the row over the base
  have img : Γ ⊢[PRAAx] inst2 f (entry f0 i) x ≐ entry f1 i :=
    (jet_map_at f (succ d) x f0 i hi).eqSymm.eqTrans (entry_congr m01 (.eqRefl i))
  have divImg : Γ ⊢[PRAAx] coeffDivisible q J p (inst2 f (entry f0 i) x) := by
    ipra_rw [img] using [subst_coeffDivisible]
    exact divJ
  have divD := divisible_descent f g q D J x y p (entry f0 i) ret scal
    (scalar_action_entry_reduced c0 a p i hi) divImg
  have zD := project_divisible_zero p q D D (entry f0 i) h2 qpos dvdq (le_refl D) divD
  exact (entry_congr mD.eqSymm (.eqRefl i)).eqTrans
    ((jet_map_at projectBody (succ d) (pairT p D) f0 i hi).eqTrans zD)

omit [MonicCoefficients] [PackedMonicCoefficients] in
/-- Vanishing below `m` of the reduced multiplication series of `p` descends from the extension
to the base packet, for any reductions modulo `p` of the two packets. -/
theorem reduced_vanish_descent_hom (f g : PTm 2) (p q D R S J r s U T V W x y d a m : PTm n)
    (h2 : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (dvdq : Γ ⊢[PRAAx] dvd p q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hU : Γ ⊢[PRAAx] lt U (pw p D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J)) (hV : Γ ⊢[PRAAx] lt V (pw p J))
    (homD : Γ ⊢[PRAAx] coeffHom projectBody q D R S p D U T (pairT p D))
    (homJ : Γ ⊢[PRAAx] coeffHom projectBody q J r s p J V W (pairT p J))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g q D x y)
    (scal : Γ ⊢[PRAAx] homNatScale g q J q D y)
    (van : Γ ⊢[PRAAx] jetVanish p J (succ d) (scalarAction p J V W d
      (inst2 projectBody (inst2 f a x) (pairT p J)) p) m) :
    Γ ⊢[PRAAx] jetVanish p D (succ d) (scalarAction p D U T d (inst2 projectBody a (pairT p D)) p) m := by
  unfold jetVanish
  ipra_enter [hi,hm] with [h2,hq,dvdq,hD,hR,hU,hJ,hr,hV,homD,homJ,hom,ret,scal,van] using
    [subst_scalarAction,subst_coeffZero,
    LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,subst_inst2,
    subst_coeffHom,subst_coeffRetraction,subst_homNatScale,subst_jetVanish,dvd,rem,pw]
  ipra_scope i sh Δ shifting [p,q,D,R,S,J,r,s,U,T,V,W,x,y,d,a,m]
  exact reduced_row_descent_hom f g p' q' D' R' S' J' r' s' U' T' V' W' x' y' d' a' i h2 hq dvdq hD hR hU
    hJ hr hV homD homJ hom ret scal hi (jet_vanish_at _ _ _ _ _ i van hi hm)

/-- A vanishing row of the reduced multiplication series of `p` over an extension is a vanishing
row over the base packet. -/
theorem reduced_row_descent (f g : PTm 2) (p k D R S J r s x y d a i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom f (pw p k) D R S (pw p k) J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g (pw p k) D x y)
    (scal : Γ ⊢[PRAAx] homNatScale g (pw p k) J (pw p k) D y)
    (hi : Γ ⊢[PRAAx] lt i (succ d))
    (rowJ : Γ ⊢[PRAAx] entry (scalarAction p J (residueRelation (pw p k) p J r) zero d
      (inst2 projectBody (inst2 f a x) (pairT p J)) p) i ≐ coeffZero p J) :
    Γ ⊢[PRAAx] entry (scalarAction p D (residueRelation (pw p k) p D R) zero d
      (inst2 projectBody a (pairT p D)) p) i ≐ coeffZero p D := by
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hq : Γ ⊢[PRAAx] le two (pw p k) := le_trans h2 (le_base_pw hk)
  have dvdq := base_divides_power p k h2 hk
  exact reduced_row_descent_hom f g p (pw p k) D R S J r s _ zero _ zero x y d a i h2 hq dvdq hD hR
    (residue_relation_lt _ p D R pos) hJ hr (residue_relation_lt _ p J r pos)
    (full_hom _ p D R S zero hq h2 dvdq hD hR) (full_hom _ p J r s zero hq h2 dvdq hJ hr)
    hom ret scal hi rowJ

/-- Vanishing below `m` of the reduced multiplication series of `p` descends from the extension
to the base packet. -/
theorem reduced_vanish_descent (f g : PTm 2) (p k D R S J r s x y d a m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom f (pw p k) D R S (pw p k) J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g (pw p k) D x y)
    (scal : Γ ⊢[PRAAx] homNatScale g (pw p k) J (pw p k) D y)
    (van : Γ ⊢[PRAAx] jetVanish p J (succ d) (scalarAction p J (residueRelation (pw p k) p J r) zero d
      (inst2 projectBody (inst2 f a x) (pairT p J)) p) m) :
    Γ ⊢[PRAAx] jetVanish p D (succ d) (scalarAction p D (residueRelation (pw p k) p D R) zero d
      (inst2 projectBody a (pairT p D)) p) m := by
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hq : Γ ⊢[PRAAx] le two (pw p k) := le_trans h2 (le_base_pw hk)
  have dvdq := base_divides_power p k h2 hk
  exact reduced_vanish_descent_hom f g p (pw p k) D R S J r s _ zero _ zero x y d a m h2 hq dvdq hD hR
    (residue_relation_lt _ p D R pos) hJ hr (residue_relation_lt _ p J r pos)
    (full_hom _ p D R S zero hq h2 dvdq hD hR) (full_hom _ p J r s zero hq h2 dvdq hJ hr)
    hom ret scal van

/-- From an action of a square root of `−δ` over an extension with split coefficient maps: the
multiplication series of `p` of the base packet, reduced modulo `p`, vanishes below `p²` and its
coefficient at `p²` squares to one. -/
theorem base_leading_square (f g : PTm 2) (p k D R S J r s x y a δ α G : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hpar : Γ ⊢[PRAAx] par p ≐ one) (big : Γ ⊢[PRAAx] lt two p)
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (hk : Γ ⊢[PRAAx] le one k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hdk : Γ ⊢[PRAAx] lt (p * p + p * p + p + p) k)
    (hom : Γ ⊢[PRAAx] coeffHom f (pw p k) D R S (pw p k) J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g (pw p k) D x y)
    (scal : Γ ⊢[PRAAx] homNatScale g (pw p k) J (pw p k) D y)
    (αfix : Γ ⊢[PRAAx] coeffMul (pw p k) J r s (coeffUnit (pw p k) J r s) α ≐ α)
    (sq : Γ ⊢[PRAAx] coeffMul (pw p k) J r s α α ≐
      coeffScale (pw p k) J (pred (pw p k)) (coeffScalar (pw p k) J r s δ))
    (real : let d := p * p + p * p + p + p
      Γ ⊢[PRAAx] jetRescale (pw p k) J r s (succ d) α (translatedCoordinate p k J r s d (inst2 f a x)) ≐
        evalJet (pw p k) J r s d (succ d) (translatedCoordinate p k J r s d (inst2 f a x)) G) :
    let d := p * p + p * p + p + p
    let U := residueRelation (pw p k) p D R
    let A := inst2 projectBody a (pairT p D)
    let u := coeffUnit p D U zero
    let b := entry (scalarAction p D U zero (p * p) A p) (p * p)
    Γ ⊢[PRAAx] jetVanish p D (succ d) (scalarAction p D U zero d A p) (p * p) ⋏
      coeffMul p D U zero u (coeffMul p D U zero b b) ≐ u := by
  intro d U A u b
  have pos := le_trans Common.one_le_two hp.andE₁
  have ext := speed_leading_square p k J r s (inst2 f a x) δ α G hp hpar big miss hk hJ hr hdk αfix sq real
  have van := reduced_vanish_descent f g p k D R S J r s x y d a (p * p) hp hk hD hR hJ hr hom ret scal
    ext.andE₁
  have hu : Γ ⊢[PRAAx] lt U (pw p D) := residue_relation_lt (pw p k) p D R pos
  have hodd : Γ ⊢[PRAAx] p ≐ succ (half p + half p) := (odd_of hpar).eqTrans (by ipra_ring)
  exact .andI van (prime_leading_square p (half p) D U A hp hodd hD hu van)

#print axioms scalar_action_entry_reduced
#print axioms base_leading_square
#print axioms reduced_vanish_descent
#print axioms reduced_vanish_descent_hom
#print axioms reduced_row_descent_hom
#print axioms reduced_row_descent

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
