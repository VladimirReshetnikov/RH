import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedScale

/-! Split the actual monic power action at any two nonnegative
exponents. Their initial scalar factors need only agree as rationals. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedPowers

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalHorner (qmul)
open GaussianScalarDiagonalDeterminant (diagonal)
open RationalGaussianEmbedding (embed)
open TerminalIndexedAction (action power advance start)
open TerminalIndexedScale (commute combine)
open TerminalIndexedMatrix (same mul assoc compose symm trans refl)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def schema (A B m : PTm n) : BFm n := .all m (.all (Syn.shift m)
  (.eq (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))
       (cell (Syn.shift (Syn.shift B)) (var 1) (var 0))))

theorem schema_eq (A B m : PTm n) : formula (schema A B m) = same A B m := rfl

private theorem scale_step (A B C d m : PTm n)
    (h : Γ ⊢[PRAAx] same (mul A (diagonal d m m) m) B m) :
    Γ ⊢[PRAAx] same (mul (mul A C m) (diagonal d m m) m) (mul B C m) m :=
  TerminalIndexedMatrix.trans (assoc A C (diagonal d m m) m)
    (TerminalIndexedMatrix.trans (compose (refl A m) (symm (commute d C m)))
      (TerminalIndexedMatrix.trans (symm (assoc A (diagonal d m m) C m)) (compose h (refl C m))))

def scale (F G m x y z j : PTm n) :=
  same (mul (power F G m x j) (diagonal (embed y) m m) m) (power F G m z j) m
ipra_subst scale

private def check (F G m x y z j : PTm n) :=
  schema (mul (power F G m x j) (diagonal (embed y) m m) m) (power F G m z j) m

private theorem check_eq (F G m x y z j : PTm n) :
    formula (check F G m x y z j) = scale F G m x y z j := rfl

theorem scaled (F G m x y z j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (h : Γ ⊢[PRAAx] qmul (embed x) (embed y) ≐ embed z) : Γ ⊢[PRAAx] scale F G m x y z j := by
  let S := check (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift x)
    (Syn.shift y) (Syn.shift z) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,check_eq,subst_scale,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold scale
      exact TerminalIndexedMatrix.trans (compose (start F G m x hm) (refl (diagonal (embed y) m m) m))
        (TerminalIndexedMatrix.trans (combine (embed x) (embed y) (embed z) m h) (symm (start F G m z hm)))
    · simp only [S,check_eq,subst_scale,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hm,len,hf] using [subst_length,subst_rowShape]
      unfold scale at ih ⊢
      ipra_scope i sh Δ shifting [F,G,m,x,y,z]
      exact TerminalIndexedMatrix.trans (compose (advance F' G' m' x' i hm len hf) (refl (diagonal (embed y') m' m') m'))
        (TerminalIndexedMatrix.trans (scale_step _ _ (action F' G' m') _ _ ih) (symm (advance F' G' m' z' i hm len hf)))
  simp only [S,check_eq] at all
  ipra_elim all at j using [subst_scale]

def split (F G m x y z j k : PTm n) :=
  same (mul (power F G m x j) (power F G m y k) m) (power F G m z (j+k)) m
ipra_subst split

private def splitCheck (F G m x y z j k : PTm n) :=
  schema (mul (power F G m x j) (power F G m y k) m) (power F G m z (j+k)) m

private theorem split_eq (F G m x y z j k : PTm n) :
    formula (splitCheck F G m x y z j k) = split F G m x y z j k := rfl

theorem add (F G m x y z j k : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (h : Γ ⊢[PRAAx] qmul (embed x) (embed y) ≐ embed z) : Γ ⊢[PRAAx] split F G m x y z j k := by
  let S := splitCheck (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift x)
    (Syn.shift y) (Syn.shift z) (Syn.shift j) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,split_eq,subst_split,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold split
      ipra_rw [add_zero j]
      exact TerminalIndexedMatrix.trans (compose (refl (power F G m x j) m) (start F G m y hm)) (scaled F G m x y z j hm len hf h)
    · simp only [S,split_eq,subst_split,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hm,len,hf] using [subst_length,subst_rowShape]
      unfold split at ih ⊢
      ipra_rw [add_succ (Syn.shift j) (var 0)]
      ipra_scope i sh Δ shifting [F,G,m,x,y,z,j]
      let A := power F' G' m' x' j'
      let B := power F' G' m' y' i
      let C := action F' G' m'
      exact TerminalIndexedMatrix.trans (compose (refl A m') (advance F' G' m' y' i hm len hf))
        (TerminalIndexedMatrix.trans (symm (assoc A B C m')) (TerminalIndexedMatrix.trans (compose ih (refl C m'))
          (symm (advance F' G' m' z' (j'+i) hm len hf))))
  simp only [S,split_eq] at all
  ipra_elim all at k using [subst_split]

#print axioms add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedPowers
