import IPRADerivations.Analysis.Polynomials.Products.RationalAddressComposition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorCertified

/-! # Integer values after extending and reflecting the polynomial table

Read a signed literal through a dictionary on a larger pool. The first
block reads the original constant. Its partner reads the same integer
at every sampled point, independently of the conjugation precision. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length stores entry_congr extendByIdentity extend_before)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length subst_stores subst_extendByIdentity)
open Pairing (dictionary dictionary_entry expanded expanded_size expanded_second)
open RationalAddressMap (fixesLookup)
open RationalArithmetic (select_one)
open RationalIntegerNormalization (integerCode)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open TerminalLatticeCyclic (scale_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i p q N T F C L M B : PTm n}

def literalLabels (W B L N m i : PTm n) :=
  Fm.all (le (var 0) (Syn.shift N) ⟶ Fm.all (le (var 0) (Syn.shift (Syn.shift N)) ⟶
    evaluation (Syn.shift (Syn.shift W)) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift i))
      (get (Syn.shift (Syn.shift B)) (literal (Syn.shift (Syn.shift L)) (var 1) (var 0))) ≐
      signed (var 1) (var 0)))

ipra_subst literalLabels [Syn.subst_shift,Syn.shift_subst,subst_evaluation,subst_signed,subst_get,subst_literal]

theorem literal_lt (L m : PTm n) (hp : Γ ⊢[PRAAx] le p N) (hq : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] lt (literal L p q) (length (library L m N)) :=
  lt_congr (.eqRefl _) (library_size _ _ _).eqSymm
    (Order.lt_succ_of_le (add_le_add_left (length L) (pairT_mono hp hq)))

theorem fixed_literal (F u : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hp : Γ ⊢[PRAAx] le p N) (hq : Γ ⊢[PRAAx] le q N)
    (stored : Γ ⊢[PRAAx] stores M zero (library L m N))
    (ok : Γ ⊢[PRAAx] fixesLookup (pool F m M u) B) :
    Γ ⊢[PRAAx] evaluation (pool F m M u) m i (get B (literal L p q)) ≐ signed p q := by
  ipra_specialize ok at (literal L p q) as e using [fixesLookup]
  have inc := le_congr (zero_add _) (.eqRefl _) stored.andE₁
  exact (target_congr m i e).eqTrans ((prefix_read F m u i stored inc (literal_lt L m hp hq)).eqTrans
    (literal_value F m L N u i p q hi hp hq))

theorem reflected_literal (F C u : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hp : Γ ⊢[PRAAx] le p N) (hq : Γ ⊢[PRAAx] le q N)
    (stored : Γ ⊢[PRAAx] stores M zero (expanded F C (library L m N) m))
    (size : Γ ⊢[PRAAx] length M ≐ T) :
    let J := library L m N
    let A := expanded F C J m
    let D := extendByIdentity (dictionary J) (length A) (succ T)
    let B := redirect (pairT T zero) D
    Γ ⊢[PRAAx] evaluation (pool F m M u) m i (get B (literal L p q)) ≐ signed p q := by
  intro J A D B
  let j := literal L p q
  have hj := literal_lt L m hp hq
  have inc := le_congr (zero_add _) (.eqRefl _) stored.andE₁
  have h : Γ ⊢[PRAAx] lt j (length A) := lt_congr (.eqRefl _) (expanded_size _ _ _ _).eqSymm
    (lt_of_lt_of_le hj (le_add_right _ _))
  have hT := lt_of_lt_of_le h (le_trans (le_congr (.eqRefl _) size inc) (le_succ_self _))
  have read := read_dictionary (W := pairT T zero) D
    (lt_congr (.eqRefl _) (congrSucc (fst_pair _ _)).eqSymm hT)
  have e := dictionary_entry (.eqRefl A) h
  have a : Γ ⊢[PRAAx] Pairing.mate J j ≐ length J+j :=
    select_one _ _ _ (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ hj))
  have idx := read.eqTrans ((extend_before (dictionary J) hT h).eqTrans (e.andE₁.eqTrans a))
  have hk := lt_congr a (.eqRefl _) e.andE₂
  have z := Foundations.FiniteSetExponential.rem_of_lt (Common.pos_of_one_le (Common.one_le_succ _))
    (lt_of_lt_of_le hj (le_succ_self _))
  have row := (entry_congr (.eqRefl J) z.eqSymm).eqTrans (literal_row L m N p q hp hq)
  refine (evaluation_congr _ _ _ idx).eqTrans ((prefix_read F m u i stored inc hk).eqTrans ?_)
  unfold evaluation
  ipra_rw [pool_in_range F m A u _ (lt_of_lt_of_le hk (le_succ_self _)),
    expanded_second F C J m j hj,row] using [TerminalGeneratorProjection.subst_target,subst_samples,
    Pairing.subst_partner]
  exact (unscaled _ _ _ _ i (scale_positive _ _ _) hi).eqTrans
    (RationalReducedComposition.constant_mod _ _ _ _ _ (le_trans (Common.one_le_succ _) hi))

theorem fixed_labels (F u : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (stored : Γ ⊢[PRAAx] stores M zero (library L m N))
    (ok : Γ ⊢[PRAAx] fixesLookup (pool F m M u) B) :
    Γ ⊢[PRAAx] literalLabels (pool F m M u) B L N m i := by
  unfold literalLabels
  ipra_enter [hp,hq] with [hi,stored,ok] using [subst_evaluation,subst_signed,subst_get,subst_literal,
    subst_pool,subst_stores,subst_library,RationalAddressMap.subst_fixesLookup]
  exact fixed_literal _ _ hi hp hq stored ok

theorem reflected_labels (F C u : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m)
    (stored : Γ ⊢[PRAAx] stores M zero (expanded F C (library L m N) m))
    (size : Γ ⊢[PRAAx] length M ≐ T) :
    let J := library L m N
    let A := expanded F C J m
    let D := extendByIdentity (dictionary J) (length A) (succ T)
    Γ ⊢[PRAAx] literalLabels (pool F m M u) (redirect (pairT T zero) D) L N m i := by
  dsimp only
  unfold literalLabels
  ipra_enter [hp,hq] with [hi,stored,size] using [subst_evaluation,subst_signed,subst_get,subst_literal,
    subst_pool,subst_stores,subst_library,subst_length,subst_extendByIdentity,Pairing.subst_dictionary,
    Pairing.subst_expanded,subst_redirect]
  exact reflected_literal _ _ _ hi hp hq stored size

theorem literal_labels_at {W : PTm n} (h : Γ ⊢[PRAAx] literalLabels W B L N m i)
    (hp : Γ ⊢[PRAAx] le p N) (hq : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] evaluation W m i (get B (literal L p q)) ≐ signed p q := by
  ipra_specialize h at p as row with [hp] using [literalLabels,LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift',subst_evaluation,subst_signed,subst_get,subst_literal]
  ipra_elim row at q with [hq] using [subst_evaluation,subst_signed,subst_get,subst_literal]

#print axioms fixed_labels
#print axioms reflected_labels
#print axioms literal_labels_at
#print axioms literal_lt
#print axioms fixed_literal
#print axioms reflected_literal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
