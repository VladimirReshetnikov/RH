import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGlobalScale
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.RationalTableRows
import IPRADerivations.Analysis.Polynomials.Products.RationalAddressScale
import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Foundations.SequenceSegments

/-! # Computing a global multiplier before extending the coefficient list

When all addresses lie inside the original list, extending the list
does not change any coefficient, even though the address decoder
uses the length of the extended list as part of its modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalAddressScale

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr stores
  subst_stores stored_lt stored_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table_lookup tables_equal subst_table)
open RationalMatrixValuation (globalScale subst_globalScale globalScale_nonzero globalScale_bound)
open RationalPrimeValuation (value nonzero)
open private body from IPRADerivations.Analysis.Polynomials.Products.RationalAddressScale

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d h k L M y i : PTm n} {f : PTm 2}

def address (f : PTm 2) (y h k i : PTm n) :=
  let w := quo i k
  cell (inst2 f (quo w h) y) (rem w h) (rem i k)

def inRange (f : PTm 2) (L y d h k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d * Syn.shift h * Syn.shift k) ⟶
    lt (address f (Syn.shift y) (Syn.shift h) (Syn.shift k) (var 0)) (length (Syn.shift L)))

def content (f : PTm 2) (L m y d h k : PTm n) :=
  globalScale (matrix f L m y d h k) (d*h*k) m

ipra_subst address [subst_cell]
ipra_subst inRange [subst_address,subst_length,Syn.subst_shift,Syn.shift_subst]
ipra_subst content [subst_globalScale,subst_matrix]

theorem inRange_at (hr : Γ ⊢[PRAAx] inRange f L y d h k)
    (hi : Γ ⊢[PRAAx] lt i (d*h*k)) :
    Γ ⊢[PRAAx] lt (address f y h k i) (length L) := by
  ipra_elim hr at i with [hi] using [inRange,subst_address,subst_length]

theorem read_in_range (hi : Γ ⊢[PRAAx] lt i (length L)) :
    Γ ⊢[PRAAx] read L i ≐ entry L i :=
  entry_congr (.eqRefl _) (rem_of_lt (Common.pos_of_one_le (Common.one_le_succ _))
    (Order.lt_succ_of_le (le_of_lt hi)))

theorem read_prefix (hs : Γ ⊢[PRAAx] stores M zero L) (hi : Γ ⊢[PRAAx] lt i (length L)) :
    Γ ⊢[PRAAx] read M i ≐ read L i := by
  have ht := lt_congr (zero_add _) (.eqRefl _) (stored_lt hs hi)
  exact (read_in_range ht).eqTrans ((entry_congr (.eqRefl _) (zero_add i).eqSymm).eqTrans
    ((stored_at hs hi).eqTrans (read_in_range hi).eqSymm))

theorem matrix_cell (f : PTm 2) (L y : PTm n) {m j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (d*h*k)) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrix f L m y d h k) i j ≐ entry (read L (address f y h k i)) j := by
  refine (table_lookup (body f) _ _ _ _ _ hi hj).eqTrans ?_
  unfold address
  ipra_eval [body]
  have left := fst_pair (Γ := Γ) (pairT L y) (pairT h k)
  have right := snd_pair (Γ := Γ) (pairT L y) (pairT h k)
  have idx := congrAp2 quoF (congrAp2 quoF (.eqRefl i) right.sndE) right.fstE
  have eq := congrInst2 f idx left.sndE
  ipra_rw [eq] using [subst_cell,subst_read,subst_entry]

theorem matrix_prefix (m : PTm n) (hs : Γ ⊢[PRAAx] stores M zero L)
    (hr : Γ ⊢[PRAAx] inRange f L y d h k) :
    Γ ⊢[PRAAx] matrix f M m y d h k ≐ matrix f L m y d h k := by
  refine tables_equal _ _ _ _ _ _ ?_
  ipra_enter [hi,hj] with [hs,hr] using [subst_stores,subst_inRange,subst_table]
  ipra_scope [i,j] sh Δ shifting [L,M,y]
  have ht := inRange_at hr hi
  exact (matrix_cell f M' y' hi hj).eqTrans ((entry_congr (read_prefix hs ht) (.eqRefl _)).eqTrans
    (matrix_cell f L' y' hi hj).eqSymm)

theorem exponent_prefix (m p : PTm n) (hs : Γ ⊢[PRAAx] stores M zero L)
    (hr : Γ ⊢[PRAAx] inRange f L y d h k) :
    Γ ⊢[PRAAx] ZT.eq (exponent f M m y p d h k) (exponent f L m y p d h k) := by
  unfold exponent
  ipra_rw [matrix_prefix m hs hr] using [ZT.eq,RationalMatrixValuation.subst_pivotEntry,
    RationalPrimeValuation.subst_value,subst_matrix]
  exact ZT.derive rfl

theorem content_nonzero (f : PTm 2) (L m y d h k : PTm n) :
    Γ ⊢[PRAAx] nonzero (content f L m y d h k) :=
  globalScale_nonzero _ _ _

theorem content_bound (m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] stores M zero L) (hr : Γ ⊢[PRAAx] inRange f L y d h k) :
    Γ ⊢[PRAAx] zle (exponent f M m y p d h k) (value p (content f L m y d h k)) :=
  RationalPrimeValuationOrder.zle_congr (exponent_prefix m p hs hr).eqSymm (ZT.derive rfl)
    (globalScale_bound _ _ _ hp)

#print axioms read_prefix
#print axioms matrix_cell
#print axioms matrix_prefix
#print axioms exponent_prefix
#print axioms content_nonzero
#print axioms content_bound

end LeanProofs.IPRA.Analysis.RationalAddressScale
