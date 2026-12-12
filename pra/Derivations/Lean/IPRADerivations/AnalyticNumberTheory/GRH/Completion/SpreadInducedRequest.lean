import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadInducedMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRestrictedTranslate

/-! Package the retained coordinates in the existing greedy request.
Its last field stores the projection and the original request, so
every program can recover the same table throughout selection. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedRequest

open_ipra
open SpreadGreedyStack (datum target fields)
open SpreadRestrictedTranslate (input params)
open SpreadInducedAction (layout compressed index operator coisometry stable on_image)
open SpreadOrthogonalProjector (gram)
open SpreadTranslatedUnitary (action)
open SpreadTranslatedTable (reference)
open SpreadTranslatedArray (coordinates cost)
open SpreadTranslatedMoment (budget limit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def payload : PTm 1 := sndT (sndT (sndT (sndT (sndT (sndT (sndT (var 0)))))))

def rows := fstT payload
def original := sndT payload

def request (R a L M c z f u : PTm n) :=
  input a L c z f (pairT R (input a M c z f u))

ipra_subst request [SpreadRestrictedTranslate.subst_input]

theorem keys (R a L M c z f u : PTm n) :
    let x := request R a L M c z f u
    let y := input a M c z f u
    let d := c*pw (succ z) f
    Γ ⊢[PRAAx] layout original rows R L M d x y ⋏ (succ (fstT x) ≐ succ a) ⋏
      (succ (fstT y) ≐ succ a) ⋏ (fstT (sndT y) ≐ d) := by
  intro x y d
  have l := fields (Γ := Γ) a d L (c*pw z f) (params c z f (pairT R y))
  have m := fields (Γ := Γ) a d M (c*pw z f) (params c z f u)
  have e : Γ ⊢[PRAAx] inst1 payload x ≐ pairT R y := by
    ipra_eval [inst1,payload,x,request,input,datum,params]
  have h : Γ ⊢[PRAAx] inst1 original x ≐ y := by
    simp only [inst1,original,subst_sndT]
    exact e.sndE
  have k : Γ ⊢[PRAAx] inst1 rows x ≐ R := by
    simp only [inst1,rows,subst_fstT]
    exact e.fstE
  exact .andI (.andI h (.andI k (.andI l.andE₂.andE₂.andE₁
    (.andI m.andE₂.andE₂.andE₁ l.andE₂.andE₁))))
    (.andI (congrSucc l.andE₁) (.andI (congrSucc m.andE₁) m.andE₂.andE₁))

def retained (S : PTm 3) := compressed original rows S

theorem inherit_bound (S : PTm 3) (p inv U : PTm 2) (R a L M c z f u A H : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hc : Γ ⊢[PRAAx] le one c)
    (hr : Γ ⊢[PRAAx] coisometry R L M)
    (hs : Γ ⊢[PRAAx] stable U (gram R L M) (succ a) M (input a M c z f u))
    (act : Γ ⊢[PRAAx] action S p inv U (succ a) M (c*pw (succ z) f) (input a M c z f u))
    (bound : Γ ⊢[PRAAx] budget S (succ a) M (c*pw (succ z) f) (input a M c z f u) A H L) :
    let x := request R a L M c z f u
    let d := c*pw (succ z) f
    let T := retained S
    let D := cost T (succ a) L d x
    Γ ⊢[PRAAx] action T (index original p) (index original inv) (operator original rows U)
      (succ a) L d x ⋏
      le (L*ap2 (sumF (reference (coordinates T))) (d*(succ a*d)) x) (limit (succ a) d A (D*D*H)) := by
  intro x d T D
  have h := keys (Γ := Γ) R a L M c z f u
  have hd := Common.one_le_mul _ _ hc (pw_one_le (Common.one_le_succ z) f)
  exact .andI (on_image original rows S p inv U R (succ a) L M d x _ h.andE₁ hr hs act)
    (SpreadInducedAction.paid original rows S p inv U R (succ a) L M d x _ h.andE₁ h.andE₂.andE₁
      h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂ hd hr hs act A H hL bound)

#print axioms inherit_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedRequest
