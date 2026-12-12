import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchJetRowFold

/-! Sum the row sizes of one lift over the places of one of the two
fixed weight types. The bound keeps the main term and common row reserve
separate at the actual period's denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchLiftFold

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open PrimeRemainderHarmonicBound (logNum)
open TerminalGainArchScaledJet (jet)
open TerminalGainArchJetRowFold (cost data lengths subst_jet subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The datum at a lift includes its row count and common price mesh. -/
def pack (N M L E V x : PTm n) := pairT N (data M L E V x)

private abbrev arg (x : PTm n) := sndT (sndT (sndT (sndT x)))

def term (rows : PTm 2) (i N M L E V x : PTm n) :=
  ap2 (sumF (cost rows)) N (data M L E V (pairT i x))

ipra_subst term [subst_data,subst_ap2]
ipra_subst pack [subst_data]

private def atPlace (rows : PTm 2) (i y : PTm n) :=
  let z := sndT y
  term rows i (fstT y) (fstT z) (fstT (sndT z)) (fstT (sndT (sndT z)))
    (fstT (sndT (sndT (sndT z)))) (arg z)

ipra_subst atPlace [arg,subst_term,subst_ap2]

def places (rows : PTm 2) : PTm 2 := atPlace rows (var 0) (var 1)

theorem read (rows : PTm 2) (i N M L E V x : PTm n) :
    Γ ⊢[PRAAx] inst2 (places rows) i (pack N M L E V x) ≐ term rows i N M L E V x := by
  ipra_eval [places,subst_atPlace]
  dsimp only [atPlace,term,arg,pack,data]
  ipra_pair_simp

/-- The original row bounds over all places of this type, expressed without
flattening or changing the indices of the row program. -/
def geometry (rows : PTm 2) (H x k N a w e g : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift H) ⟶
    lengths rows (pairT (var 0) (Syn.shift x)) (Syn.shift k) (Syn.shift N) (Syn.shift a)
      (Syn.shift w) (Syn.shift e) (Syn.shift g))

/-- Each place pays the distinguished-row cost and `k` copies of its own
weight price. The slack is funded using the largest row count of any lift. -/
theorem lift (rows : PTm 2) (H M L E V b k N T a w off g x : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hb : Γ ⊢[PRAAx] le one b)
    (hk : Γ ⊢[PRAAx] le one k) (hN : Γ ⊢[PRAAx] le k N) (hT : Γ ⊢[PRAAx] le N T)
    (hg : Γ ⊢[PRAAx] le one g)
    (firstBox : Γ ⊢[PRAAx] le (a+(b+off+g)) (pw b two))
    (middleBox : Γ ⊢[PRAAx] le (w+g) (pw b two))
    (lastBox : Γ ⊢[PRAAx] le g (pw b two))
    (paid : let B := pw b two; Γ ⊢[PRAAx] le (M*(fact B*pw B B)) L)
    (prices : let F := fact L; let A := logNum M F b
      Γ ⊢[PRAAx] le (two*E*A+V+num 4*E*quo F M) (num 30*E*A))
    (shape : Γ ⊢[PRAAx] geometry rows H x k N a w (b+off+g) g) :
    Γ ⊢[PRAAx] le (ap2 (sumF (places rows)) H (pack N M L E V x))
      (H*(jet M L E V a+k*jet M L E V w+
        (b+off+T*g)*(num 30*E*logNum M (fact L) b))) := by
  apply sum_le_uniform_bound
  ipra_enter [hi] with [hM,hb,hk,hN,hT,hg,firstBox,middleBox,lastBox,paid,prices]
    using [subst_pack,subst_jet,fact,logNum,S,subst_ap2]
  ipra_scope i sh Δ shifting [M,L,E,V,b,k,N,T,a,w,off,g,x]
  let e := b'+off'+g'
  let C := num 30*E'*logNum M' (fact L') b'
  have shapeAt := shape.allOpen.wk.impE hi
  rw [show Syn.shift (b+off+g) = e by simp only [e,b',off',g',Syn.shift,PTm.subst_add]] at shapeAt
  have pl := TerminalGainArchJetRowFold.place rows M' L' E' V' b' k' N' a' w' e g' (pairT i x')
    hM hb hk hN (le_trans hg (le_add_left _ _)) hg firstBox middleBox lastBox paid prices shapeAt
  have cap : Δ ⊢[PRAAx] le (monus k' one) k' := Common.monus_le_self _ _
  have R : Δ ⊢[PRAAx] N' ≐ one+monus N' one := eq_add_of_le (le_trans hk hN)
  have tail : Δ ⊢[PRAAx] e+monus N' one*g' ≐ b'+off'+N'*g' := by
    ipra_lc [e] -natEq (congrMul R (.eqRefl g'))
  have boxes : Δ ⊢[PRAAx] le (e+monus N' one*g') (b'+off'+T'*g') :=
    le_congr tail.eqSymm (.eqRefl _) (add_le_add_left _ (mul_le_mul_right g' hT))
  have p := le_trans pl (add_le_add₂ (add_le_add_left _ (mul_le_mul_right (jet M' L' E' V' w') cap))
    (mul_le_mul_right C boxes))
  exact le_congr (read rows i N' M' L' E' V' x').eqSymm (.eqRefl _) p

#print axioms lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchLiftFold
