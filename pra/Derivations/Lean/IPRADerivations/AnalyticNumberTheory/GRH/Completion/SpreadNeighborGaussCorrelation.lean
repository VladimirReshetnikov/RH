import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussDifference

/-! The exact squared modulus identity in natural pieces. P−M,
R−S are real and imaginary entries on one common scale. For each
shift the difference between the two columns below is the real
part of the autocorrelation, so a one-sided bound suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Panel where
  P : PTm 2
  M : PTm 2
  R : PTm 2
  S : PTm 2

def dot (T A B C D : PTm 2) :=
  addBody (addBody (shifted T A B) (shifted T B A))
    (addBody (shifted T C D) (shifted T D C))

def diagonal (T : PTm 2) (Z : Panel) :=
  addBody (addBody (shifted T Z.P Z.P) (shifted T Z.M Z.M))
    (addBody (shifted T Z.R Z.R) (shifted T Z.S Z.S))

def off (T : PTm 2) (Z : Panel) := dot T Z.P Z.M Z.R Z.S
def loss (Z : Panel) (N x : PTm n) := monus (ap2 (sumF Z.M) N x) (ap2 (sumF Z.P) N x)

ipra_subst loss

theorem diagonal_sum (T V : PTm 2) (Z : Panel) (N x : PTm n)
    (h : Γ ⊢[PRAAx] translations T V N x) :
    Γ ⊢[PRAAx] let a := ap2 (sumF Z.P) N x
      let b := ap2 (sumF Z.M) N x
      let c := ap2 (sumF Z.R) N x
      let d := ap2 (sumF Z.S) N x
      ap2 (sumF (diagonal T Z)) N (pairT N x) ≐ (a*a+b*b)+(c*c+d*d) := by
  unfold diagonal
  exact (sum_add _ _ _ _).eqTrans (congrAdd
    ((sum_add _ _ _ _).eqTrans (congrAdd (difference _ V _ _ _ _ h) (difference _ V _ _ _ _ h)))
    ((sum_add _ _ _ _).eqTrans (congrAdd (difference _ V _ _ _ _ h) (difference _ V _ _ _ _ h))))

theorem off_sum (T V : PTm 2) (Z : Panel) (N x : PTm n)
    (h : Γ ⊢[PRAAx] translations T V N x) :
    Γ ⊢[PRAAx] let a := ap2 (sumF Z.P) N x
      let b := ap2 (sumF Z.M) N x
      let c := ap2 (sumF Z.R) N x
      let d := ap2 (sumF Z.S) N x
      ap2 (sumF (off T Z)) N (pairT N x) ≐ (a*b+b*a)+(c*d+d*c) := by
  unfold off dot
  exact (sum_add _ _ _ _).eqTrans (congrAdd
    ((sum_add _ _ _ _).eqTrans (congrAdd (difference _ V _ _ _ _ h) (difference _ V _ _ _ _ h)))
    ((sum_add _ _ _ _).eqTrans (congrAdd (difference _ V _ _ _ _ h) (difference _ V _ _ _ _ h))))

private theorem discard (c d : PTm n) :
    Γ ⊢[PRAAx] le (c*d+d*c) (c*c+d*d) := by
  ipra_rcases le_total c d as l | l <;> ipra_le sl l * sl l

theorem negative_part (a b c d C H : PTm n)
    (h : Γ ⊢[PRAAx] le (C*C*((a*a+b*b)+(c*c+d*d))) (C*C*((a*b+b*a)+(c*d+d*c))+H*H)) :
    Γ ⊢[PRAAx] le (C*monus b a) H := by
  ipra_rcases le_total b a as l | l with [h]
  · change _ ⊢[PRAAx] monus b a ≐ zero at l
    ipra_rw [l,mul_zero]
    exact zero_le _
  · apply Common.le_of_sq_le
    ipra_rw [eq_add_of_le l] at h
    ipra_le sl h + 𝔞 C*𝔞 C*sl (discard c d)

theorem bound (T V B : PTm 2) (Z : Panel) (N x C H y : PTm n)
    (h : Γ ⊢[PRAAx] translations T V N x)
    (allShifts : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift (C*C)*inst2 (diagonal T Z) (var 0) (Syn.shift (pairT N x)))
        (Syn.shift (C*C)*inst2 (off T Z) (var 0) (Syn.shift (pairT N x))+
          Syn.shift one*inst2 B (var 0) (Syn.shift y))))
    (budget : Γ ⊢[PRAAx] le (ap2 (sumF B) N y) (H*H)) :
    Γ ⊢[PRAAx] le (C*loss Z N x) H := by
  have e := sum_scaled_le_weighted_pair (diagonal T Z) (off T Z) B (C*C) (C*C)
    one (pairT N x) (pairT N x) y N allShifts
  have diag := diagonal_sum T V Z N x h
  have cross := off_sum T V Z N x h
  ipra_rw [diag,cross,one_mul] at e
  exact negative_part _ _ _ _ _ _
    (le_trans e (Common.add_le_add (le_refl _) budget))

#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
