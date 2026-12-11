import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryGaussCorrelation
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootConjugateComplement
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalOuterProductSum
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport

/-! Read the squared modulus of the native ordinary Gauss sum as a
finite matrix indexed by a residue and an additive shift. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryGaussRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul)
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianRationalConjugation (point point_congr subst_point)
open GaussianRationalConjugationFiniteOperations (pointBody point_body_at point_sum)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr subst_sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (row row_entry rowFirst row_sum_at)
open GaussianRationalHorner (qmul qmul_canonical subst_qmul)
open GaussianRationalMatrixFiniteSums (sum_split)
open GaussianRationalMetric (bounded)
open GaussianRationalNormSquareTransport (value)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qadd_commutative)
open TwistThetaCandidateReadback (primeCharacter subst_primeCharacter)
open TwistThetaOrdinaryGaussCorrelation (prime_character_mod)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gaussEntry (P p a : PTm n) : PTm n := qmul (primeCharacter P a) (rootSample p P (rem a P))
ipra_subst gaussEntry [subst_qmul, subst_primeCharacter, subst_rootSample]

def gaussBody : PTm 2 := gaussEntry (fstT (var 1)) (sndT (var 1)) (var 0)
def gaussSum (P p : PTm n) : PTm n := sum gaussBody P (pairT P p)
ipra_subst gaussSum [subst_sum]

theorem gauss_entry_at (P p a : PTm n) : Γ ⊢[PRAAx] inst2 gaussBody a (pairT P p) ≐ gaussEntry P p a := by
  simp only [gaussBody, inst2, subst_gaussEntry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (gaussEntry (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair P p, snd_pair P p, .eqRefl a] using [subst_gaussEntry]

private theorem entry_period (P p a : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] gaussEntry P p (P+a) ≐ gaussEntry P p a := by
  let b := rem a P
  have r : Γ ⊢[PRAAx] rem (P+a) P ≐ b :=
    (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] P+a ≐ P*one+a) (.eqRefl P)).eqTrans
      (rem_add_mul (Common.pos_of_one_le hP) one a)
  have reductions : Γ ⊢[PRAAx] primeCharacter P (rem (P+a) P) ≐ primeCharacter P b := by
    ipra_congr (primeCharacter (var 0) (var 1) : PTm 2) with [.eqRefl P, r] using [subst_primeCharacter]
  have char : Γ ⊢[PRAAx] primeCharacter P (P+a) ≐ primeCharacter P a :=
    (prime_character_mod P (P+a) hP).eqSymm.eqTrans (reductions.eqTrans (prime_character_mod P a hP))
  have phase : Γ ⊢[PRAAx] rootSample p P (rem (P+a) P) ≐ rootSample p P b := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, .eqRefl P, r]
      using [subst_rootSample]
  exact qmul_congr char phase

/-- An arbitrary translated full cycle has exactly the original
Gauss sum, by splitting at both offsets and comparing periodic rows. -/
theorem shifted_gauss_sum (P p x : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] sum (offB gaussBody) P (pairT x (pairT P p)) ≐ gaussSum P p := by
  let d := pairT P p
  let a := sum gaussBody x d
  let b := sum (offB gaussBody) P (pairT x d)
  let c := gaussSum P p
  have same : Γ ⊢[PRAAx] sum (offB gaussBody) x (pairT P d) ≐ a := by
    ipra_qsum_congr [_hi] with [hP] using [d]
    ipra_scope i sh Δ
    exact (gauss_entry_at (sh P) (sh p) (sh P+i)).eqTrans
      ((entry_period (sh P) (sh p) i hP).eqTrans (gauss_entry_at (sh P) (sh p) i).eqSymm)
  have add : Γ ⊢[PRAAx] GaussianRationalHorner.qadd a b ≐ GaussianRationalHorner.qadd a c :=
    (GaussianRationalMatrixFiniteSums.sum_split gaussBody x P d).eqSymm.eqTrans
      ((sum_index_congr gaussBody (add_comm x P) (.eqRefl d)).eqTrans
        ((GaussianRationalMatrixFiniteSums.sum_split gaussBody P x d).eqTrans ((qadd_congr (.eqRefl c) same).eqTrans (qadd_commutative c a))))
  exact (qadd_sub_cancel a b (sum_canonical _ _ _)).eqSymm.eqTrans
    ((qsub_congr add (.eqRefl a)).eqTrans (qadd_sub_cancel a c (sum_canonical _ _ _)))

def pairedMatrix : PTm 3 :=
  let d := var 2
  qmul (gaussEntry (fstT d) (sndT d) (var 0+var 1)) (point (gaussEntry (fstT d) (sndT d) (var 0)))

theorem paired_entry (P p x h : PTm n) :
    Γ ⊢[PRAAx] inst3 pairedMatrix x h (pairT P p) ≐ qmul (gaussEntry P p (x+h)) (point (gaussEntry P p x)) := by
  simp only [pairedMatrix, inst3, subst_qmul, subst_point, subst_gaussEntry, subst_fstT, subst_sndT, PTm.subst_add,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (qmul (gaussEntry (var 0) (var 1) (var 2)) (point (gaussEntry (var 0) (var 1) (var 3))) : PTm 4)
    with [fst_pair P p, snd_pair P p, .eqRefl (x+h), .eqRefl x] using [subst_qmul, subst_gaussEntry, subst_point]

private theorem paired_row (P p x : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] row pairedMatrix x P (pairT P p) ≐ qmul (gaussSum P p) (point (gaussEntry P p x)) := by
  let d := pairT P p
  let q := point (gaussEntry P p x)
  refine (?_ : Γ ⊢[PRAAx] _ ≐ sum (multiplyBody (offB gaussBody)) P (pairT q (pairT x d))).eqTrans ?_
  · ipra_qsum_congr [_hi] using [q, d, subst_point, subst_gaussEntry]
    ipra_scope i sh Δ
    exact (paired_entry (sh P) (sh p) (sh x) i).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_congr (.eqRefl _) (gauss_entry_at (sh P) (sh p) (sh x+i)).eqSymm))
  · exact (sum_multiply (offB gaussBody) q P (pairT x d)).eqTrans
      ((qmul_congr (.eqRefl q) (shifted_gauss_sum P p x hP)).eqTrans (qmul_commutative _ _))

/-- Expanding the Gauss square only reindexes one finite residue sum
and leaves the actual sampled roots in every matrix entry. -/
theorem gauss_square_as_matrix (P p : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rowFirst pairedMatrix P P (pairT P p) ≐ value (gaussSum P p) := by
  let d := pairT P p
  let G := gaussSum P p
  refine (?_ : Γ ⊢[PRAAx] _ ≐ sum (multiplyBody (pointBody gaussBody)) P (pairT G d)).eqTrans ?_
  · ipra_qsum_congr [_hi] with [hP] using [G, d, subst_gaussSum]
    ipra_scope i sh Δ
    rw [point_body_at]
    exact (paired_row (sh P) (sh p) i hP).eqTrans
      (qmul_congr (.eqRefl _) (point_congr (gauss_entry_at (sh P) (sh p) i).eqSymm))
  · exact (sum_multiply (pointBody gaussBody) G P d).eqTrans (qmul_congr (.eqRefl G) (point_sum gaussBody P d).eqSymm)

#print axioms shifted_gauss_sum
#print axioms gauss_square_as_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryGaussRows
