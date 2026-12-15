import IPRADerivations.Algebra.FiniteAlgebra.ClearedCoordinates
import IPRADerivations.Algebra.FiniteAlgebra.ResidueProducts
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiniteFubini

/-! # Reducing a rational product in a finite basis

A natural tensor gives the structure constants. Use the same table
for the exact rational computation and its two modular sums. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraEmbedding
  (basisProductEntry subst_basisProductEntry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetResidueProducts
  (productCoordinate row_body_at subst_data)
open private body data from IPRADerivations.Algebra.FiniteAlgebra.ResidueProducts
open LeanProofs.IPRA.Analysis
open RationalPrimeDivisibility
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr)
open RationalFiniteFubini (rowFirst rowSumBody row_sum_at subst_rowFirst)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def term (T X Y i j l : PTm n) :=
  multiply (multiply (entry X i) (entry Y j)) (natCode (basisProductEntry T i j l))
ipra_subst term [subst_multiply,subst_entry,subst_natCode,subst_basisProductEntry]

private def rationalBody : PTm 3 :=
  term (fstT (var 2)) (fstT (sndT (var 2))) (fstT (sndT (sndT (var 2))))
    (var 0) (var 1) (sndT (sndT (sndT (var 2))))

def rationalCoordinate (T m X Y l : PTm n) :=
  rowFirst rationalBody m m (data T X Y l)
ipra_subst rationalCoordinate [subst_rowFirst,subst_data]

private theorem term_at (T X Y i j l : PTm n) :
    Γ ⊢[PRAAx] inst3 rationalBody (fstT (pairT i (data T X Y l))) j (sndT (pairT i (data T X Y l)))
      ≐ term T X Y i j l := by
  refine (congrInst3 rationalBody (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans ?_
  simp only [rationalBody,data,inst3,subst_term,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have tail := snd_pair (Γ := Γ) T (pairT X (pairT Y l))
  ipra_congr (term (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [fst_pair T _,tail.fstE,tail.sndE.fstE,.eqRefl i,.eqRefl j,tail.sndE.sndE]

private theorem row_agreement (p k c d m T X Y A B i l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] clearedTable p k c m X A) (hy : Γ ⊢[PRAAx] clearedTable p k d m Y B)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] agreesAt p k
      (multiply (natCode (c*d)) (RationalFiniteFubini.row rationalBody i m (data T X Y l)))
      (natCode (ap2 (sumF (rowB body)) m (pairT i (data T A B l)))) := by
  refine scaled_natural_sum (GaussianRationalFubini.rowBody rationalBody) (rowB body) _ _ _ _ _ _ hp ?_
  ipra_enter [hj] with [hp,hx,hy,hi] using [subst_prime,subst_clearedTable,subst_data]
  exact agree_congr (multiply_congr (.eqRefl _) (term_at _ _ _ _ (var 0) _).eqSymm)
    (natCode_congr (row_body_at _ _ _ _ (var 0) _).eqSymm) (cleared_term _ hp hx hy hi hj)

theorem coordinate_agreement (p k c d m T X Y A B l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] clearedTable p k c m X A) (hy : Γ ⊢[PRAAx] clearedTable p k d m Y B) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode (c*d)) (rationalCoordinate T m X Y l))
      (natCode (productCoordinate (pw p k) T m A B l)) := by
  refine agree_chain hp ?_ (reverse_agreement hp (agree_remainder _ _ _ hp))
  refine scaled_natural_sum (rowSumBody rationalBody) (oB body) _ _ _ _ _ _ hp ?_
  ipra_enter [hi] with [hp,hx,hy] using [subst_prime,subst_clearedTable,subst_data]
  exact agree_congr (multiply_congr (.eqRefl _) (row_sum_at _ (var 0) _ _).eqSymm)
    (natCode_congr (oB_at _ (var 0) _ _).eqSymm)
    (row_agreement _ _ _ _ _ _ _ _ _ _ _ _ hp hx hy hi)

private def vectorBody : PTm 2 :=
  rationalCoordinate (fstT (var 1)) (fstT (sndT (var 1)))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

def rationalProduct (T m X Y : PTm n) :=
  sequence vectorBody m (data T m X Y)
ipra_subst rationalProduct [subst_sequence,subst_data]

theorem rational_product_at (T m X Y l : PTm n) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] entry (rationalProduct T m X Y) l ≐ rationalCoordinate T m X Y l := by
  refine (sequence_decode vectorBody hl).eqTrans ?_
  simp only [vectorBody,data,inst2,subst_rationalCoordinate,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) T (pairT m (pairT X Y))
  ipra_congr (rationalCoordinate (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair T _,tail.fstE,tail.sndE.fstE,tail.sndE.sndE,.eqRefl l]

theorem cleared_product_table (p k c d m T X Y A B C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] clearedTable p k c m X A) (hy : Γ ⊢[PRAAx] clearedTable p k d m Y B)
    (hc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift C) (var 0) ≐ productCoordinate (pw (Syn.shift p) (Syn.shift k)) (Syn.shift T)
        (Syn.shift m) (Syn.shift A) (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] clearedTable p k (c*d) m (rationalProduct T m X Y) C := by
  unfold clearedTable
  ipra_enter [hl] with [hp,hx,hy] using [subst_prime,subst_clearedTable,subst_rationalProduct]
  have pair := coordinate_agreement _ _ _ _ _ (Syn.shift T) _ _ _ _ (var 0) hp hx hy
  have e := hc.allOpen.wk.impE hl
  exact agree_congr (multiply_congr (.eqRefl _)
    (rational_product_at (Syn.shift T) _ (Syn.shift X) (Syn.shift Y) _ hl).eqSymm)
    (natCode_congr e.eqSymm) pair

#print axioms coordinate_agreement
#print axioms rational_product_at
#print axioms cleared_product_table

end LeanProofs.IPRA.Algebra.FiniteAlgebra
