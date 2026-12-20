import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixQuotient
import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianLatticeGeometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianHermitianNewton

/-! # Clearing denominators in matrix products and changes of basis

For a square Gaussian matrix, `clearMap A c N` scales every entry by the
natural number `c`. Integrality of that matrix certifies a common denominator.
The product rule works in arbitrary rectangular sizes. In the square case
we also transport an integral matrix between bases and recover its factors
when the inverse matrices are known. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMatrixTransport

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalHorner (ofGaussian subst_ofGaussian qmul)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalPowerAlgebra (qmul_commutative)
open ComplexLogarithmRemainder (oneCode)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul subst_naturalPoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianPrimeScaling (qmul_naturalPoint_ofGaussian_oneCode)
open GaussianIntegerCell (isIntCell_natural isIntCell_congr isIntCell_div_prime subst_isIntCell)
open GaussianIntegerCells
open RationalPrimeDivisibility (matDivisible subst_matDivisible matDivisible_at)
open SpreadCodedMatrixAlgebra
open SpreadCodedLatticeGeometry (rightMap_scale_natural pull_scale_natural)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadNeighborTraceForm (pull compose)
open SpreadOrthogonalProjector (adjoint gram)
open SpreadMatrixTrace (reverse_product same assoc pre post flip chain)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B E F G N U V X Y a b c p q : PTm n}

def clearMap (X c N : PTm n) := matScale (naturalPoint c) X N N

ipra_subst clearMap [subst_matScale, subst_naturalPoint]

theorem clear_integer (c : PTm n) (h : Γ ⊢[PRAAx] integerCells X N) :
    Γ ⊢[PRAAx] integerCells (clearMap X c N) N :=
  integerCells_matScale (isIntCell_natural c) h

theorem clear_twice (X N a b : PTm n) :
    Γ ⊢[PRAAx] same (clearMap X (a*b) N) (clearMap (clearMap X b N) a N) N N :=
  flip (chain (matScale_mul _ _ _ _ _) (matScale_congr (natural_point_mul _ _) (same_refl _ _ _)))

theorem clear_more (a : PTm n) (h : Γ ⊢[PRAAx] integerCells (clearMap X b N) N) :
    Γ ⊢[PRAAx] integerCells (clearMap X (a*b) N) N :=
  integerCells_congr_same (clear_twice _ _ _ _) (clear_integer _ h)

theorem clear_again (b : PTm n) (h : Γ ⊢[PRAAx] integerCells (clearMap X a N) N) :
    Γ ⊢[PRAAx] integerCells (clearMap X (a*b) N) N := by
  ipra_rw [mul_comm a b] using [subst_integerCells,subst_clearMap]
  exact clear_more b h

theorem clear_copy (h : Γ ⊢[PRAAx] same A B N N)
    (b : Γ ⊢[PRAAx] integerCells (clearMap B c N) N) :
    Γ ⊢[PRAAx] integerCells (clearMap A c N) N :=
  integerCells_congr_same (matScale_congr (.eqRefl _) h) b

theorem clear_post (a : Γ ⊢[PRAAx] integerCells (clearMap A c N) N)
    (b : Γ ⊢[PRAAx] integerCells B N) :
    Γ ⊢[PRAAx] integerCells (clearMap (rightMap A B N N N) c N) N :=
  integerCells_congr_same (flip (rightMap_scale_left _ _ _ _ _ _)) (integerCells_rightMap a b)

theorem clear_pre (a : Γ ⊢[PRAAx] integerCells A N)
    (b : Γ ⊢[PRAAx] integerCells (clearMap B c N) N) :
    Γ ⊢[PRAAx] integerCells (clearMap (rightMap A B N N N) c N) N :=
  integerCells_congr_same (flip (rightMap_scale_right _ _ _ _ _ _)) (integerCells_rightMap a b)

/-- Denominators multiply under composition, including for rectangular matrices. -/
theorem integerRect_clear_product {A B M K N p q : PTm n}
    (a : Γ ⊢[PRAAx] integerRect (matScale (naturalPoint p) A M K) M K)
    (b : Γ ⊢[PRAAx] integerRect (matScale (naturalPoint q) B K N) K N) :
    Γ ⊢[PRAAx] integerRect (matScale (naturalPoint (p*q)) (rightMap A B M K N) M N) M N :=
  integerRect_of_same (flip (rightMap_scale_natural p q A B M K N)) (integerRect_rightMap a b)

theorem clear_product (a : Γ ⊢[PRAAx] integerCells (clearMap A p N) N)
    (b : Γ ⊢[PRAAx] integerCells (clearMap B q N) N) :
    Γ ⊢[PRAAx] integerCells (clearMap (rightMap A B N N N) (p*q) N) N :=
  integerRect_clear_product (M := N) (K := N) (N := N) (p := p) (q := q) (A := A) (B := B) a b

/-- Scale by the reciprocal of a natural number. -/
def divideMap (U c N : PTm n) := matScale (ofGaussian oneCode c) U N N

ipra_subst divideMap [subst_matScale, subst_ofGaussian]

/-- Scaling by two mutually inverse factors restores every canonical entry,
including for rectangular matrices. -/
theorem scale_roundtrip {M d : PTm n} (inv : Γ ⊢[PRAAx] qmul c d ≐ qone)
    (h : Γ ⊢[PRAAx] canonicalCells A M N) :
    Γ ⊢[PRAAx] same (matScale c (matScale d A M N) M N) A M N :=
  ipra_chain chain [matScale_mul c d A M N, matScale_congr inv (same_refl A M N), matScale_one A M N h]

theorem divide_clear (hc : Γ ⊢[PRAAx] le one c) (h : Γ ⊢[PRAAx] canonicalCells A N N) :
    Γ ⊢[PRAAx] same (divideMap (clearMap A c N) c N) A N N :=
  scale_roundtrip ((qmul_commutative _ _).eqTrans (qmul_naturalPoint_ofGaussian_oneCode hc)) h

theorem clear_divide (hc : Γ ⊢[PRAAx] le one c) (h : Γ ⊢[PRAAx] canonicalCells A N N) :
    Γ ⊢[PRAAx] same (clearMap (divideMap A c N) c N) A N N :=
  scale_roundtrip (qmul_naturalPoint_ofGaussian_oneCode hc) h

/-- Cancel a common positive denominator on both sides of a matrix equality. -/
theorem clear_injective (hc : Γ ⊢[PRAAx] le one c)
    (ha : Γ ⊢[PRAAx] canonicalCells A N N) (hb : Γ ⊢[PRAAx] canonicalCells B N N)
    (h : Γ ⊢[PRAAx] same (clearMap A c N) (clearMap B c N) N N) :
    Γ ⊢[PRAAx] same A B N N :=
  ipra_chain chain [flip (divide_clear hc ha), matScale_congr (.eqRefl _) h, divide_clear hc hb]

/-- If A B = c I, divide just one factor to obtain an exact inverse. -/
theorem divide_left_inverse (hc : Γ ⊢[PRAAx] le one c)
    (h : Γ ⊢[PRAAx] same (rightMap A B N N N) (clearMap (matId N) c N) N N) :
    Γ ⊢[PRAAx] same (rightMap (divideMap A c N) B N N N) (matId N) N N :=
  ipra_chain chain [rightMap_scale_left (ofGaussian oneCode c) A B N N N,
    matScale_congr (.eqRefl _) h, divide_clear hc (matId_canonical N)]

theorem divide_right_inverse (hc : Γ ⊢[PRAAx] le one c)
    (h : Γ ⊢[PRAAx] same (rightMap A B N N N) (clearMap (matId N) c N) N N) :
    Γ ⊢[PRAAx] same (rightMap A (divideMap B c N) N N N) (matId N) N N :=
  ipra_chain chain [rightMap_scale_right (ofGaussian oneCode c) A B N N N,
    matScale_congr (.eqRefl _) h, divide_clear hc (matId_canonical N)]

theorem divide_pull (hc : Γ ⊢[PRAAx] le one c) (a : Γ ⊢[PRAAx] canonicalCells A N N)
    (g : Γ ⊢[PRAAx] canonicalCells G N N)
    (h : Γ ⊢[PRAAx] same (pull G A N) (clearMap G (c*c) N) N N) :
    Γ ⊢[PRAAx] same (pull G (divideMap A c N) N) G N N := by
  let Y := divideMap A c N
  have u := chain (flip (pull_scale_natural G Y N c))
    (chain (pull_congr (same_refl _ _ _) (clear_divide hc a)) h)
  exact clear_injective (Common.one_le_mul _ _ hc hc) (rightMap_canonical _ _ _ _ _) g u

theorem divide_integer (hq : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] integerCells X N)
    (g : Γ ⊢[PRAAx] matDivisible q one X N N) :
    Γ ⊢[PRAAx] integerCells (divideMap X q N) N := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [hq,h,g] using [subst_prime,subst_integerCells,subst_matDivisible,
    subst_divideMap,subst_isIntCell,subst_cell]
  exact isIntCell_congr (matScale_at _ _ _ _ _ _ hi hj).eqSymm
    (isIntCell_div_prime hq (integerCells_at h hi hj) (matDivisible_at g hi hj))

/-- Multiply an input matrix on the left by U and on the right by V. -/
def transport (U X V N : PTm n) := rightMap U (rightMap X V N N N) N N N

ipra_subst transport [subst_rightMap]

theorem transport_pull (G U X V N : PTm n) :
    Γ ⊢[PRAAx] same (pull G (transport U X V N) N)
      (pull (pull (pull G U N) X N) V N) N N :=
  chain (compose G U (rightMap X V N N N) N) (compose (pull G U N) X V N)

theorem transport_integer (a : Γ ⊢[PRAAx] integerCells (matScale (naturalPoint p) A N N) N)
    (x : Γ ⊢[PRAAx] integerCells X N)
    (b : Γ ⊢[PRAAx] integerCells (matScale (naturalPoint q) B N N) N) :
    Γ ⊢[PRAAx] integerCells (matScale (naturalPoint (p*q)) (transport A X B N) N N) N :=
  clear_product a (clear_pre x b)

theorem transport_mid (U V : PTm n) (h : Γ ⊢[PRAAx] same X Y N N) :
    Γ ⊢[PRAAx] same (transport U X V N) (transport U Y V N) N N :=
  pre U N (post V N h)

/-- If `U A = c I`, multiplying a canonical rectangular matrix by `A` and
then by `U` scales every entry by `c`. -/
theorem cancel_scaled_front {M : PTm n}
    (u : Γ ⊢[PRAAx] same (rightMap U A N N N) (matScale c (matId N) N N) N N)
    (x : Γ ⊢[PRAAx] canonicalCells X N M) :
    Γ ⊢[PRAAx] same (rightMap U (rightMap A X N N M) N N M) (matScale c X N M) N M :=
  ipra_chain chain [flip (assoc U A X N N N M), post X M u,
    rightMap_scale_left c (matId N) X N N M, matScale_congr (.eqRefl c) (rightMap_id_left X N M x)]

/-- Moving a scalar identity out of a product requires no canonical inputs. -/
theorem scalar_between (z L R M K D : PTm n) :
    Γ ⊢[PRAAx] same (rightMap L (rightMap (matScale z (matId K) K K) R K K D) M K D)
      (matScale z (rightMap L R M K D) M D) M D := by
  refine ipra_chain chain [pre L M (rightMap_scale_left z (matId K) R K K D),
    rightMap_scale_right z L (rightMap (matId K) R K K D) M K D, matScale_congr (.eqRefl z) ?_]
  ipra_gauss_mat_mul

/-- Pulling back a Gram matrix amounts to multiplying its rectangular factor. -/
theorem pull_gram {M : PTm n} (B : PTm n) (h : Γ ⊢[PRAAx] same A (gram F M N) N N) :
    Γ ⊢[PRAAx] same (pull A B N) (gram (rightMap F B M N N) M N) N N := by
  change Γ ⊢[PRAAx] same A (rightMap (adjoint F M N) F N M N) N N at h
  change Γ ⊢[PRAAx] same (rightMap (adjoint B N N) (rightMap A B N N N) N N N)
    (rightMap (adjoint (rightMap F B M N N) M N) (rightMap F B M N N) N M N) N N
  ipra_gauss_mat_mul [h, reverse_product (Γ := Γ) F B M N N]

/-- Pull commutation back along a split injection, even in unequal dimensions. -/
theorem commute_of_split {M Ω Ω' Z D : PTm n}
    (hΩ : Γ ⊢[PRAAx] same Ω' (rightMap D (rightMap Ω B M M N) N M N) N N)
    (hDB : Γ ⊢[PRAAx] same (rightMap D B N M N) (matId N) N N)
    (hZ : Γ ⊢[PRAAx] same Z (rightMap (rightMap B X M N N) D M N M) M M)
    (h : Γ ⊢[PRAAx] same (rightMap Z Ω M M M) (rightMap Ω Z M M M) M M) :
    Γ ⊢[PRAAx] same (rightMap X Ω' N N N) (rightMap Ω' X N N N) N N := by
  refine ipra_chain chain [?_, pre D N (post B N h), ?_]
  all_goals ipra_gauss_mat_mul [hΩ, hZ, hDB]

theorem cancel_front (u : Γ ⊢[PRAAx] same (rightMap U A N N N) (matId N) N N)
    (x : Γ ⊢[PRAAx] canonicalCells X N N) :
    Γ ⊢[PRAAx] same (rightMap U (rightMap A X N N N) N N N) X N N := by
  ipra_gauss_mat_mul [u]

theorem cancel_back (v : Γ ⊢[PRAAx] same (rightMap B V N N N) (matId N) N N)
    (x : Γ ⊢[PRAAx] canonicalCells X N N) :
    Γ ⊢[PRAAx] same (rightMap (rightMap X B N N N) V N N N) X N N := by
  ipra_gauss_mat_mul [v]

theorem transport_roundtrip (left : Γ ⊢[PRAAx] same (rightMap A B N N N) (matId N) N N)
    (right : Γ ⊢[PRAAx] same (rightMap E F N N N) (matId N) N N)
    (h : Γ ⊢[PRAAx] canonicalCells X N N) :
    Γ ⊢[PRAAx] same (transport A (transport B X E N) F N) X N N := by
  unfold transport
  ipra_gauss_mat_mul [left, right]

theorem transport_finish (a : Γ ⊢[PRAAx] integerCells (clearMap A c N) N)
    (x : Γ ⊢[PRAAx] integerCells X N)
    (v : Γ ⊢[PRAAx] same (rightMap B V N N N) (matId N) N N) :
    Γ ⊢[PRAAx] integerCells (rightMap (clearMap (transport A X B N) c N) V N N N) N := by
  have t := cancel_back v (canonicalCells_of_integerCells x)
  have g := chain (assoc A (rightMap X B N N N) V N N N N) (pre A N t)
  exact integerCells_congr_same (rightMap_scale_left _ _ _ _ _ _) (clear_copy g (clear_post a x))

theorem transport_start (u : Γ ⊢[PRAAx] same (rightMap U A N N N) (matId N) N N)
    (y : Γ ⊢[PRAAx] same (rightMap Y X N N N) (matId N) N N)
    (b : Γ ⊢[PRAAx] canonicalCells B N N)
    (g : Γ ⊢[PRAAx] integerCells Y N)
    (a : Γ ⊢[PRAAx] integerCells (clearMap U p N) N)
    (t : Γ ⊢[PRAAx] integerCells (clearMap (transport A X B N) c N) N) :
    Γ ⊢[PRAAx] integerCells (clearMap B (p*c) N) N := by
  have d := pre Y N (cancel_front u (rightMap_canonical X B N N N))
  have f := chain d (cancel_front y b)
  exact clear_copy (flip f) (clear_pre g (clear_product a t))

theorem transport_left_inverse (u : Γ ⊢[PRAAx] same (rightMap U A N N N) (matId N) N N)
    (x : Γ ⊢[PRAAx] integerCells X N)
    (b : Γ ⊢[PRAAx] integerCells (clearMap B c N) N) :
    Γ ⊢[PRAAx] integerCells (rightMap U (clearMap (transport A X B N) c N) N N N) N := by
  have g := cancel_front u (rightMap_canonical X B N N N)
  exact integerCells_congr_same (rightMap_scale_right _ _ _ _ _ _) (clear_copy g (clear_pre x b))

theorem transport_return (v : Γ ⊢[PRAAx] same (rightMap B V N N N) (matId N) N N)
    (y : Γ ⊢[PRAAx] same (rightMap X Y N N N) (matId N) N N)
    (a : Γ ⊢[PRAAx] canonicalCells A N N)
    (x : Γ ⊢[PRAAx] integerCells X N)
    (g : Γ ⊢[PRAAx] integerCells Y N)
    (b : Γ ⊢[PRAAx] integerCells (clearMap V q N) N)
    (t : Γ ⊢[PRAAx] integerCells (clearMap (transport A X B N) c N) N) :
    Γ ⊢[PRAAx] integerCells (clearMap A (c*q) N) N := by
  have r := cancel_back v (canonicalCells_of_integerCells x)
  have d := chain (assoc A (rightMap X B N N N) V N N N N) (pre A N r)
  have f := chain (post Y N d) (cancel_back y a)
  exact clear_copy (flip f) (clear_post (clear_product t b) g)

#print axioms integerRect_clear_product
#print axioms divide_integer
#print axioms divide_left_inverse
#print axioms divide_right_inverse
#print axioms divide_pull
#print axioms transport_pull
#print axioms transport_integer
#print axioms scalar_between
#print axioms pull_gram
#print axioms commute_of_split
#print axioms cancel_scaled_front
#print axioms transport_roundtrip
#print axioms transport_start
#print axioms transport_return

end LeanProofs.IPRA.Analysis.GaussianMatrixTransport
