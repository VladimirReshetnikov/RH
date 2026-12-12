import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalPlaces

/-! A prime may require its own lattice. Test XB = BY with B of full
rank and all entries of Y integral at the prime. Cancellation of the
determinant of B takes place before computing any valuation, so B
needs neither an integral inverse nor a unit determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalLattice

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalReciprocal (reciprocal reciprocal_identity)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianScalarDeterminant (scalarDet scalar_det_canonical scalar_det_congr)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalDeterminantPrimeIntegral (determinant_integral denominator_valuation_zero)
open RationalGaussianEmbedding (embed_eq_iff)
open RationalMonicPlaceIntegralCertificate (denominatorBit denominator_bit_sound)
open RationalMonicScalarNorm (agreementBit agreement_sound)
open RationalPrimeProductHeight (signedBounds signedCap)
open RationalPrimeValuation (ratio value nonzero congr_value)
open RationalRowSpanGaussianEmbedding (matrix matrix_shape)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding subst_determinant)
open TerminalLocalPower (iterate valuations)
open TerminalLocalPlaces (active of_active)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def action (X B Y m : PTm n) :=
  rank (matrix B m m) m m ≐ m ⋏
    agreementBit (matrixProduct (matrix X m m) (matrix B m m) m)
      (matrixProduct (matrix B m m) (matrix Y m m) m) m ≐ one

theorem determinant_eq (X B Y m : PTm n) (h : Γ ⊢[PRAAx] action X B Y m) :
    Γ ⊢[PRAAx] rationalEq (determinant Y m) (determinant X m) := by
  let b := scalarDet (matrix B m m) m
  have hn := GaussianScalarDeterminantFullRank.scalar_det_nonzero_of_rank _ _
    (matrix_shape B m m) h.andE₁
  have inv := reciprocal_identity b (GaussianRationalFiniteRoots.norm_positive_of_nonzero b
    (scalar_det_canonical _ _) hn)
  have cancel (Z : PTm n) : Γ ⊢[PRAAx]
      qmul (qmul (scalarDet Z m) b) (reciprocal b) ≐ scalarDet Z m :=
    (qmul_associative _ _ _).eqTrans ((qmul_congr (.eqRefl _) inv).eqTrans
      (qmul_one_right _ (scalar_det_canonical _ _)))
  have e := scalar_det_congr _ _ _ (agreement_sound _ _ _ h.andE₂)
  have equal : Γ ⊢[PRAAx] qmul (scalarDet (matrix Y m m) m) b ≐ qmul (scalarDet (matrix X m m) m) b :=
    (qmul_commutative _ _).eqTrans ((scalar_det_multiply _ _ _).eqSymm.eqTrans
      (e.eqSymm.eqTrans (scalar_det_multiply _ _ _)))
  have det := (cancel (matrix Y m m)).eqSymm.eqTrans
    ((qmul_congr equal (.eqRefl _)).eqTrans (cancel (matrix X m m)))
  exact (embed_eq_iff _ _).iffMp ((determinant_embedding Y m).eqTrans
    (det.eqTrans (determinant_embedding X m).eqSymm))

def test (A m p S B Y : PTm n) (e : ZT n) :=
  action (iterate A m (ratio p e.pos e.neg) S) B Y m ⋏ denominatorBit p Y m ≐ one

theorem sound (A m p S B Y : PTm n) (e : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A m)) (h : Γ ⊢[PRAAx] test A m p S B Y e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (determinant A m))) (ZT.ofNat m*e) := by
  let v := value p (determinant Y m)
  have hv := denominator_valuation_zero p (determinant Y m) hp
    (determinant_integral p Y m hp (denominator_bit_sound _ _ _ h.andE₂))
  have integral : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v := by
    change Γ ⊢[PRAAx] le (zero+v.neg) (v.pos+zero)
    exact le_congr ((zero_add _).eqTrans hv).eqSymm (.eqRefl _) (zero_le _)
  have power := valuations A m p e.pos e.neg S hp hn
  have eq := congr_value p _ _ hp power.andE₁ (determinant_eq _ _ _ _ h.andE₁)
  have valuation : ZT.toZ Γ v = ZT.toZ Γ (ZT.ofNat m*e+ZT.ofNat S*value p (determinant A m)) :=
    (ZT.toZ_eq eq.andE₂).trans (ZT.toZ_eq power.andE₂)
  apply zle_of_toZ (PolynomialBisection.slack (ZT.ofNat zero) v)
  have ord := zle_toZ integral
  unfold PolynomialBisection.slack
  simp only [ZT.toZ_neg,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_zero,map_zero] at valuation ord ⊢
  linear_combination ord + valuation

def row (A m T W S p : PTm n) :=
  let e := signedCap T p
  active p (determinant A m) e ⟶
    (TerminalLocalPower.test A m p e.pos e.neg S ⋎ test A m p S (fstT (entry W p)) (sndT (entry W p)) e)

def checks (A m T W C S : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶ prime (var 0) ⟶
    row (Syn.shift A) (Syn.shift m) (Syn.shift T) (Syn.shift W) (Syn.shift S) (var 0))

theorem bound (A m T W S p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A m)) (h : Γ ⊢[PRAAx] row A m T W S p) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (determinant A m))) (ZT.ofNat m*signedCap T p) := by
  refine of_active _ _ _ _ _ hp (.impI ?_)
  ipra_cases (h.wk.impE Prf.hyp0) as [direct,lattice]
  · exact TerminalLocalPower.sound _ _ _ _ _ _ hp.wk.wk hn.wk.wk direct
  · exact sound _ _ _ _ _ _ _ hp.wk.wk hn.wk.wk lattice

theorem signed (A m T W C S : PTm n) (hn : Γ ⊢[PRAAx] nonzero (determinant A m))
    (h : Γ ⊢[PRAAx] checks A m T W C S) :
    Γ ⊢[PRAAx] signedBounds T C (determinant A m) S m := by
  unfold signedBounds
  ipra_enter [hi,hp] with [hn] using [RationalPrimeValuation.subst_nonzero,subst_determinant]
  have hr := (h.allOpen.wk.wk.impE hi).impE hp
  simpa only [Syn.shift,subst_determinant] using bound _ _ _ _ _ _ hp hn hr

#print axioms determinant_eq
#print axioms signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalLattice

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitCeiling.Data

open_ipra
open LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (multiplicationMatrix)

variable {Γ : List (Fm PTm 1)}

def latticeTests (z : Data) (W : PTm 1) :=
  TerminalLocalLattice.checks (multiplicationMatrix z.F z.G z.degree) z.degree z.caps W z.cutoff z.power

theorem places_of_lattices (z : Data) (W : PTm 1)
    (full : Γ ⊢[PRAAx] z.full) (tests : Γ ⊢[PRAAx] z.latticeTests W) :
    Γ ⊢[PRAAx] z.places :=
  TerminalLocalLattice.signed _ _ _ _ _ _ (z.nonzero_of_full full) tests

#print axioms places_of_lattices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitCeiling.Data
