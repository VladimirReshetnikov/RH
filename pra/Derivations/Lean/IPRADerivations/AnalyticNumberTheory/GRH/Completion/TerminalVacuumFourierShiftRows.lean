import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierShiftDenominator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFrameCoordinateDenominator

/-! Read both integer coordinates from the stored lattice rows,
including the selected translate of the Fourier witness. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierShiftRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalArithmetic (add represents subst_add subst_represents)
open RationalGaussianEmbedding (embed)
open RationalGaussianRealPart (embedBody)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open TerminalVacuumFourierShiftDenominator (denominator numerator subst_denominator subst_numerator)
open TerminalVacuumFrameSignedTrace (traceNumerator)
open TerminalVacuumZetaCoordinate (coordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def read (T i j : PTm n) : ZT n :=
  let cell := entry (entry T i) j
  ⟨fstT cell,sndT cell⟩

def data (M P X Y Z : PTm n) := pairT (pairT M P) (pairT X (pairT Y Z))

/-- The translate row uses the actual representative at j. X and Z
are the input vector and the fixed Fourier shift. -/
def sourceData (M P X G Z j : PTm n) := data M P X (entry G j) Z

/-- The stored rows run from highest to lowest cyclotomic degree. -/
def powerRow (P i : PTm n) := monus (pred (phi P)) i

def basisSlot (s : Bool) : PTm n := if s then zero else one

def integers (s : Bool) (M P X Y Z i : PTm n) : ZT n :=
  let slot := basisSlot s
  numerator M P (read X (powerRow P i) slot) (read Y (powerRow P i) slot) (read Z (powerRow P i) slot)

def shifted (s : Bool) (M P X Y Z i : PTm n) : PTm n :=
  let slot := basisSlot s
  add (normalize (read X (powerRow P i) slot) M)
    (add (normalize (read Y (powerRow P i) slot) P) (normalize (read Z (powerRow P i) slot) (P*P)))

def signedBody (s : Bool) : ZB :=
  let c := fstT (var 1)
  let u := sndT (var 1)
  let YZ := sndT u
  let v := integers s (fstT c) (sndT c) (fstT u) (fstT YZ) (sndT YZ) (var 0)
  ⟨v.pos,v.neg⟩

def rationalBody (s : Bool) : PTm 2 :=
  let c := fstT (var 1)
  let u := sndT (var 1)
  let YZ := sndT u
  shifted s (fstT c) (sndT c) (fstT u) (fstT YZ) (sndT YZ) (var 0)

ipra_subst read [ZT.subst,subst_entry]
ipra_subst data
ipra_subst powerRow [phi,subst_ap2,PTm.subst_pred]

private theorem subst_slot {m : ℕ} (σ : Fin n → PTm m) (s : Bool) :
    Syn.subst σ (basisSlot s) = basisSlot (n := m) s := by
  cases s
  · exact (PTm.subst_succ σ zero).trans (congrArg succ (PTm.subst_zero σ))
  · exact PTm.subst_zero σ

theorem subst_integers {m : ℕ} (σ : Fin n → PTm m) (s : Bool) (M P X Y Z i : PTm n) :
    ZT.subst σ (integers s M P X Y Z i) =
      integers s (Syn.subst σ M) (Syn.subst σ P) (Syn.subst σ X) (Syn.subst σ Y) (Syn.subst σ Z) (Syn.subst σ i) := by
  simp only [integers,subst_numerator,subst_read,subst_powerRow,subst_slot]

theorem subst_shifted {m : ℕ} (σ : Fin n → PTm m) (s : Bool) (M P X Y Z i : PTm n) :
    Syn.subst σ (shifted s M P X Y Z i) =
      shifted s (Syn.subst σ M) (Syn.subst σ P) (Syn.subst σ X) (Syn.subst σ Y) (Syn.subst σ Z) (Syn.subst σ i) := by
  simp only [shifted,subst_add,subst_normalize,subst_read,subst_powerRow,subst_slot,PTm.subst_mul]

private theorem subst_integer_pos {m : ℕ} (σ : Fin n → PTm m) (s : Bool) (M P X Y Z i : PTm n) :
    Syn.subst σ (integers s M P X Y Z i).pos =
      (integers s (Syn.subst σ M) (Syn.subst σ P) (Syn.subst σ X) (Syn.subst σ Y) (Syn.subst σ Z) (Syn.subst σ i)).pos :=
  congrArg ZT.pos (subst_integers σ s M P X Y Z i)

private theorem subst_integer_neg {m : ℕ} (σ : Fin n → PTm m) (s : Bool) (M P X Y Z i : PTm n) :
    Syn.subst σ (integers s M P X Y Z i).neg =
      (integers s (Syn.subst σ M) (Syn.subst σ P) (Syn.subst σ X) (Syn.subst σ Y) (Syn.subst σ Z) (Syn.subst σ i)).neg :=
  congrArg ZT.neg (subst_integers σ s M P X Y Z i)

theorem rational_at (s : Bool) (M P X Y Z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rationalBody s) i (data M P X Y Z) ≐ shifted s M P X Y Z i := by
  ipra_eval [rationalBody,data,subst_shifted]

theorem signed_at (s : Bool) (M P X Y Z i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((signedBody s).val i (data M P X Y Z)) (integers s M P X Y Z i) := by
  let term : ZT 2 :=
    integers s (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1)))
      (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)
  let x := data M P X Y Z
  have head := fst_pair (Γ := Γ) (pairT M P) (pairT X (pairT Y Z))
  have tail := snd_pair (Γ := Γ) (pairT M P) (pairT X (pairT Y Z))
  have p : Γ ⊢[PRAAx] ((signedBody s).val i x).pos ≐ (integers s M P X Y Z i).pos := by
    change Γ ⊢[PRAAx] (ZT.subst ![i,x] term).pos ≐ _
    simp only [x,data,term,subst_integers,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr ((integers s (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)).pos : PTm 6)
      with [head.fstE,head.sndE,tail.fstE,tail.sndE.fstE,tail.sndE.sndE,.eqRefl i]
      using [subst_integers,subst_integer_pos]
  have q : Γ ⊢[PRAAx] ((signedBody s).val i x).neg ≐ (integers s M P X Y Z i).neg := by
    change Γ ⊢[PRAAx] (ZT.subst ![i,x] term).neg ≐ _
    simp only [x,data,term,subst_integers,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr ((integers s (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)).neg : PTm 6)
      with [head.fstE,head.sndE,tail.fstE,tail.sndE.fstE,tail.sndE.sndE,.eqRefl i]
      using [subst_integers,subst_integer_neg]
  exact congrAdd p q.eqSymm

/-- Every literal stored shift row has the desired common positive
denominator, for either coordinate of the quadratic integer basis. -/
theorem represented_rows (s : Bool) (M P X Y Z N : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P) :
    let d := data M P X Y Z
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      represents (inst2 (rationalBody s) (var 0) (Syn.shift d))
        ((signedBody s).val (var 0) (Syn.shift d)) (Syn.shift (denominator M P))) := by
  intro d
  unfold d
  simp only [Syn.shift,subst_data,subst_denominator]
  ipra_enter [_hi] with [hM,hP] using [one]
  ipra_scope i sh Δ
  let M' := sh M
  let P' := sh P
  let X' := sh X
  let Y' := sh Y
  let Z' := sh Z
  let slot : PTm (n+1) := basisSlot s
  let x := read X' (powerRow P' i) slot
  let y := read Y' (powerRow P' i) slot
  let z := read Z' (powerRow P' i) slot
  have rep := TerminalVacuumFourierShiftDenominator.shift_represents M' P' _ _ _ x y z hM hP
    (normalize_preserves_value x M' hM) (normalize_preserves_value y P' hP)
    (normalize_preserves_value z (P'*P') (Common.one_le_mul _ _ hP hP))
  exact GaussianRationalHorner.scalar_congr (rational_at s M' P' X' Y' Z' i).eqSymm
    (signed_at s M' P' X' Y' Z' i).eqSymm (.eqRefl _) rep

def torsionDenominator (M P : PTm n) := denominator M P*P

/-- The two calls at the two basis slots produce the original frame
argument as signed integers over M·P³, at the actual Fourier translate. -/
theorem coordinate_at_translate (s : Bool) (M P X G Z j k N : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P) :
    let x := sourceData M P X G Z j
    Γ ⊢[PRAAx] coordinate (embedBody (rationalBody s)) P k N x ≐
      embed (normalize (-(traceNumerator (signedBody s) P k N x)) (torsionDenominator M P)) :=
  TerminalVacuumFrameCoordinateDenominator.coordinate_denominator _ _ P k N _ _ _
    hP (TerminalVacuumFourierShiftDenominator.denominator_positive M P hM hP)
    (represented_rows s M P X (entry G j) Z N hM hP)

#print axioms represented_rows
#print axioms coordinate_at_translate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierShiftRows
