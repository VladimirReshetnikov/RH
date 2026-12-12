import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLevelConjugation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSingleLevel

/-! The two level tests from one mean-square bound on the product
of the residue groups. The trace identities are only needed on the
two axes, where the other group element is the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open SpreadLevelScale (Level coefficient)
open SpreadMatrixTrace (tr subst_tr)
open SpreadProjectionPairing (orthogonal)
open SpreadClassPairing (central coeff character character_at meanEnergy)
open SpreadRestriction (agrees of_character)

structure Factor (n : ℕ) where
  matrices : PTm 2
  perm : PTm 2
  inv : PTm 2
  size : PTm n
  projection : PTm n
  input : PTm n

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Factor

variable (s : Factor n)

def level (G : PTm n) : Level n :=
  ⟨s.matrices, s.perm, s.inv, s.size, G, s.projection, s.input⟩

def parameters (b d : PTm n) := pairT (pairT (coefficient b) s.projection) (pairT d s.input)

def traces (Y f : PTm 2) (d B v : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift s.size) ⟶
    tr (inst2 s.matrices (var 0) (Syn.shift s.input)) (Syn.shift d) ≐
      inst2 Y (inst2 f (var 0) (Syn.shift B)) (Syn.shift v))

def conditions (Y f : PTm 2) (G b d B v : PTm n) :=
  let k := coefficient b
  le one s.size ⋏ orthogonal s.projection s.size ⋏
    central coeff s.perm s.inv s.size G (pairT k s.projection) (pairT d s.input) ⋏
    fixesOne s.perm G (s.parameters b d) ⋏
    positive (qsub (naturalPoint two) (qmul (naturalPoint (k*k)) (cell s.projection zero zero))) ⋏
    s.traces Y f d B v

theorem character_agrees (Y f : PTm 2) (d B v : PTm n)
    (h : Γ ⊢[PRAAx] s.traces Y f d B v) :
    Γ ⊢[PRAAx] agrees (character s.matrices) Y f s.size (pairT d s.input) v B := by
  unfold agrees
  ipra_enter [hi]
  exact (character_at _ _ _ _).eqTrans (h.allOpen.wk.impE hi)

end Factor

def mass (l r : Factor n) (Y : PTm 2) (b d v : PTm n) :=
  let G := l.size*r.size
  let w := data r.size (l.parameters b d) (r.parameters b d)
  meanEnergy Y (product l.perm r.perm) G G w v

theorem both (l r : Factor n) (Y : PTm 2) (b d v : PTm n)
    (left : Γ ⊢[PRAAx] l.conditions Y first (l.size*r.size) b d r.size v)
    (right : Γ ⊢[PRAAx] r.conditions Y second (l.size*r.size) b d r.size v)
    (bound : Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (mass l r Y b d v))) :
    let G := l.size*r.size
    Γ ⊢[PRAAx] (l.level G).tests b d ⋏ (r.level G).tests b d := by
  intro G
  dsimp only [Factor.conditions] at left right
  ipra_rcases left as ⟨ha,hp,cl,fl,el,tl⟩
  ipra_rcases right as ⟨hb,hq,cr,fr,er,traces⟩
  have hg : Γ ⊢[PRAAx] le one G := by ipra_pos [ha,hb] using [G]
  let w := data r.size (l.parameters b d) (r.parameters b d)
  have a := first_action l.perm r.perm l.size r.size G _ _ v hb (range _ _ _ _ _ _ _ cl) fr
  have c := second_action l.perm r.perm r.size G _ _ v hb (range _ _ _ _ _ _ _ cr) fl
  have hl := of_character _ Y l.perm (product l.perm r.perm) first high l.size G G _ _ w v r.size
    (first_inclusion _ _ hb) (l.character_agrees _ _ _ _ _ tl) a bound
  have hr := of_character _ Y r.perm (product l.perm r.perm) second low r.size G G _ _ w v r.size
    (second_inclusion _ _ ha hb) (r.character_agrees _ _ _ _ _ traces) c bound
  exact .andI (.andI ha (.andI hg (.andI hp (.andI cl (.andI el hl)))))
    (.andI hb (.andI hg (.andI hq (.andI cr (.andI er hr)))))

#print axioms both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelProduct
