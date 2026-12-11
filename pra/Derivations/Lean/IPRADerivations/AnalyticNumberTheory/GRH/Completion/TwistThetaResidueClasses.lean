import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPhaseTransfer
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.DiophantineNumberTheory.SignedLine
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Core.EvalTactics

/-! The original positive theta prefix factors into conductor classes,
using the literal native primitive coefficient and its literal prime twist. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaResidueClasses

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul)
open ChangedLevelCharacterSamples renaming sample → observedCharacter
open GaussianRationalBlockSums (blockTotal block_body_at sum_blocks)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum subst_sum sum_congr_bounded)
open GaussianRationalFubini (row rowFirst columnFirst row_sum_at row_entry fubini)
open GaussianRationalHorner (qzero qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open RationalGaussianEmbedding (embed_zero)
open JacobiCharacter (congr_argument)
open NonprincipalExponentCoefficient (valueRow subst_valueRow)
open GeneratedExponentTables (block)
open TwistThetaCandidateReadback (primeCharacter primeThetaBody subst_primeCharacter)
open TwistThetaCharacterAmplitudes (characterData rawCharacterBody raw_character_at)
open TwistThetaGaussianParityVariation renaming sample → gaussianWeight, subst_sample → subst_gaussianWeight
open TwistThetaOriginalCoefficients (originalBody originalData)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPairExpansion (signedPoint subst_signedPoint)
open TwistThetaPanelVariation (prime_sample_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact native coefficient at a positive integer, including the
Jacobi sign of the original prime denominator. -/
def nativeTwist (q o d c N : PTm n) : PTm n := qmul (primeCharacter d N) (observedCharacter q o c N)

ipra_subst nativeTwist [ChangedLevelCharacterSamples.subst_sample, subst_primeCharacter]

private theorem sample_congr_residue (q o c x y : PTm n) (same : Γ ⊢[PRAAx] rem x q ≐ rem y q) :
    Γ ⊢[PRAAx] observedCharacter q o c x ≐ observedCharacter q o c y := by
  let T := entry (block q) o
  change Γ ⊢[PRAAx] valueRow (sndT T) (fstT T) c (rem x q) ≐ valueRow (sndT T) (fstT T) c (rem y q)
  ipra_congr (valueRow (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl (sndT T), .eqRefl (fstT T), .eqRefl c, same] using [subst_valueRow]

/-- The literal sampled product depends only on the positive lattice
representative modulo the product of the conductor and prime. -/
theorem native_twist_period (q o d c k N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] nativeTwist q o d c (q*d*k+N) ≐ nativeTwist q o d c N := by
  let index := q*d*k+N
  have qr : Γ ⊢[PRAAx] rem index q ≐ rem N q :=
    (congrAp2 remF (by dsimp only [index]; ipra_ring) (.eqRefl q)).eqTrans (rem_add_mul hq (d*k) N)
  have dr : Γ ⊢[PRAAx] rem index d ≐ rem N d :=
    (congrAp2 remF (by dsimp only [index]; ipra_ring) (.eqRefl d)).eqTrans (rem_add_mul hd (q*k) N)
  ipra_rcases (congr_argument hd dr) as ⟨positive, negative⟩
  have sign : Γ ⊢[PRAAx] primeCharacter d index ≐ primeCharacter d N := by
    unfold primeCharacter
    ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [positive, negative] using [subst_signedPoint]
  exact qmul_congr sign (sample_congr_residue q o c index N qr)

/-- The literal coefficient at the zero residue vanishes for a
nontrivial Jacobi denominator. -/
theorem native_twist_zero (q o d c : PTm n) (nontrivial : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] nativeTwist q o d c zero ≐ qzero := by
  have neq : Γ ⊢[PRAAx] neg (gcd zero d ≐ one) := by
    ipra_enter [eq] with [nontrivial]
    exact (Common.ne_of_lt nontrivial).impE (DiophantineNumberTheory.SignedLine.one_of_gcd_zero eq).eqSymm
  have mask := eqb_of_ne neq
  have positive : Γ ⊢[PRAAx] JacobiCharacter.positive d zero ≐ zero :=
    (congrMul mask (.eqRefl _)).eqTrans (zero_mul _)
  have negative : Γ ⊢[PRAAx] JacobiCharacter.negative d zero ≐ zero :=
    (congrMul mask (.eqRefl _)).eqTrans (zero_mul _)
  have sign : Γ ⊢[PRAAx] primeCharacter d zero ≐ signedPoint zero zero := by
    unfold primeCharacter
    ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [positive, negative] using [subst_signedPoint]
  exact (qmul_congr (sign.eqTrans embed_zero) (.eqRefl _)).eqTrans (qmul_zero_left _)

/-- The theta program uses that same literal product, at the original
positive integer and the original independent Gaussian clock. -/
theorem native_theta_row (q o d c s i U V j p z : PTm n) :
    Γ ⊢[PRAAx] inst2 (primeThetaBody (originalBody rawCharacterBody)) i
      (pairT d (originalData U V j p (characterData q o c s) z)) ≐
        qmul (nativeTwist q o d c (succ i)) (gaussianWeight (succ i*U) V j z p) := by
  exact (prime_sample_at rawCharacterBody i d U V j p (characterData q o c s) z).eqTrans
    (qmul_congr (qmul_congr (.eqRefl _) (raw_character_at q o c s i)) (.eqRefl _))

/-- A block-by-residue view of any original one-dimensional summand. -/
def latticeBody (f : PTm 2) : PTm 3 := inst2 f (fstT (var 2)*var 0+var 1) (sndT (var 2))

theorem lattice_at (f : PTm 2) (P b a x : PTm n) :
    Γ ⊢[PRAAx] inst3 (latticeBody f) b a (pairT P x) ≐ inst2 f (P*b+a) x := by
  simp only [latticeBody, inst3, subst_inst2, subst_fstT, subst_sndT, PTm.subst_mul, PTm.subst_add,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_pair_simp

/-- An aligned positive prefix can be traversed in residue order. At
residue index `a`, the original positive integer is `P*b+(a+1)`. -/
theorem finite_sum_by_class (f : PTm 2) (P K x : PTm n) :
    Γ ⊢[PRAAx] sum f (P*K) x ≐ columnFirst (latticeBody f) K P (pairT P x) := by
  refine (sum_blocks f P K x).eqTrans (Prf.eqTrans ?_ (GaussianRationalFubini.fubini (latticeBody f) K P (pairT P x)))
  unfold blockTotal rowFirst
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] using [subst_pairT]
  simp only [← GaussianRationalFubini.row_sum_body_at]
  let sh (w : PTm n) := Syn.shift w
  let b : PTm (n+1) := var 0
  refine (block_body_at f (sh P) b (sh x)).eqTrans (Prf.eqTrans ?_
    (row_sum_at (latticeBody f) b (sh P) (pairT (sh P) (sh x))).eqSymm)
  unfold row
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_slot] using [subst_pairT]
  simp only [← GaussianRationalFubini.row_body_at]
  let a : PTm (n+2) := var 0
  let B : PTm (n+2) := var 1
  let P' := Syn.shift (sh P)
  let x' := Syn.shift (sh x)
  exact (offset_at f (P'*B) a x').eqTrans
    ((row_entry (latticeBody f) B a (pairT P' x')).eqTrans (lattice_at f P' B a x')).eqSymm

#print axioms native_twist_period
#print axioms native_twist_zero
#print axioms native_theta_row
#print axioms finite_sum_by_class

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaResidueClasses
