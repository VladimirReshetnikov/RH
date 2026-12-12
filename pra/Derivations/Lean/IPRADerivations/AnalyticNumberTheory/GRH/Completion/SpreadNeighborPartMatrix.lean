import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborClearing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFiniteChart

/-! Compute the signed parts table of the inverse matrix after
clearing p². The remaining test at an entry is integrality after
clearing and agreement with the trace residue of its lift. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPartMatrix

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborClearing (clear subst_clear check subst_check read)
open SpreadNeighborIntegral (column subst_column)
open SpreadNeighborIntegralBasis (Basis data subst_data traceRow)
open SpreadNeighborScalar (plus minus subst_plus subst_minus)
open SpreadNeighborNumerator (subst_reads)
open SpreadNeighborFiniteChart (rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def table (B : PTm 2) (N z : PTm n) :=
  sequence (sequence B (fstT (var 1)) (pairT (var 0) (sndT (var 1)))) N (pairT N z)

ipra_subst table [subst_sequence]

variable {N i j : PTm n}

theorem at_cell (B : PTm 2) (z : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (table B N z) i j ≐ inst2 B j (pairT i z) := by
  let T : PTm 2 := sequence B (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
  have a : Γ ⊢[PRAAx] inst2 T i (pairT N z) ≐ sequence B N (pairT i z) := by
    ipra_eval [T,subst_sequence]
  exact (entry_congr ((sequence_decode T hi).eqTrans a) (.eqRefl _)).eqTrans (sequence_decode B hj)

def pair (q D : PTm n) := pairT (plus (clear q D)) (minus (clear q D))
def body : PTm 2 :=
  let z := sndT (var 1)
  pair (cell (fstT z) (fstT (var 1)) (var 0)) (sndT z)
def parts (G N D : PTm n) := table body N (pairT G D)

ipra_subst pair [subst_plus,subst_minus,subst_clear]
ipra_subst parts [subst_table]

theorem pair_congr {q a D b : PTm n} (h : Γ ⊢[PRAAx] q ≐ a) (g : Γ ⊢[PRAAx] D ≐ b) :
    Γ ⊢[PRAAx] pair q D ≐ pair a b := by
  ipra_rw [h,g] using [subst_pair]

theorem parts_at (G D : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (parts G N D) i j ≐ pair (cell G i j) D := by
  refine (at_cell body _ hi hj).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT i (pairT G D)] body ≐ _
  simp only [body,subst_pair,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have e := snd_pair (Γ := Γ) i (pairT G D)
  exact pair_congr (entry_congr (entry_congr ((congrFst e).eqTrans (fst_pair _ _))
    (fst_pair _ _)) (.eqRefl _)) ((congrSnd e).eqTrans (snd_pair _ _))

def row (B : Basis) (D i f N y G R t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    check (cell (Syn.shift G) (Syn.shift t) (var 0)) (Syn.shift D)
      (inst2 (traceRow B) (var 0) (data (Syn.shift i) (Syn.shift f)
        (column (Syn.shift R) (Syn.shift y) (Syn.shift t)) (Syn.shift y))))

def tests (B : Basis) (D i f N y G R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    row B (Syn.shift D) (Syn.shift i) (Syn.shift f) (Syn.shift N) (Syn.shift y)
      (Syn.shift G) (Syn.shift R) (var 0))

ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_check,subst_cell,subst_data,subst_column]
ipra_subst tests [Syn.subst_shift,Syn.shift_subst,subst_row]

theorem signed_cell {q D r a : PTm n} (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] check q D r) (e : Γ ⊢[PRAAx] a ≐ pair q D) :
    Γ ⊢[PRAAx] SpreadNeighborNumerator.reads q D (fstT a) (sndT a) r := by
  unfold pair at e
  ipra_rw [e,fst_pair,snd_pair] using [subst_reads]
  exact read hD h

theorem at_index {B : Basis} {D t f y G R : PTm n}
    (h : Γ ⊢[PRAAx] tests B D i f N y G R)
    (ht : Γ ⊢[PRAAx] lt t N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] check (cell G t j) D (inst2 (traceRow B) j (data i f (column R y t) y)) := by
  have v : Γ ⊢[PRAAx] row B D i f N y G R t := by ipra_elim h at t with [ht] using [subst_row]
  ipra_elim v at j with [hj] using [subst_check,subst_cell,subst_data,subst_column]

theorem signed_rows {B : Basis} {p f y G R : PTm n}
    (hD : Γ ⊢[PRAAx] le one (p*p)) (h : Γ ⊢[PRAAx] tests B (p*p) i f N y G R) :
    Γ ⊢[PRAAx] rows B p i f N y G R (parts G N (p*p)) := by
  ipra_enter [ht,hj] with [h,hD] using [subst_tests,subst_parts,subst_reads,subst_data,
    subst_column,subst_cell]
  exact signed_cell hD (at_index h ht hj) (parts_at _ _ ht hj)

#print axioms signed_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPartMatrix
