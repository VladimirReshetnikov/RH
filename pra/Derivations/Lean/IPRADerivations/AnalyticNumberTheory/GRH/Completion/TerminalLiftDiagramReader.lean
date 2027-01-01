import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchChain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchDiagramPrograms

/-! # Diagram data visible to a transition program

The three place counts in the chain payload determine the total
count. All three families share the same row input, so it suffices
to read the first one. The outer scale is stored separately. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftDiagramReader

open_ipra
open TerminalGainArchChain (pack subst_pack)
open TerminalGainArchDiagramPrograms (input subst_input)
open TerminalGainArchJetRowFold (data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f c u : PTm n}

def profile (f c u k r a b w : PTm n) :=
  pairT (pairT f (pairT c u)) (input k r a b w)

def payload (f c u k r a b w M L E V : PTm n) :=
  let arg := fun H => pack H k r M L E V (input k r a b w)
  pairT (pairT (arg c) (arg u)) (arg (monus f (c+u)))

/-- The pair layout of `TerminalLiftPayload.Family.observationInput`.
Keep the reader independent of the proofs about the full lift family. -/
def observation (t a X J D y i j h U v : PTm n) :=
  let extra := pairT (pairT i (pairT j h)) (pairT U v)
  let packed := pairT (pairT X J) (pairT D (pairT y extra))
  pairT (pairT t a) (pairT J packed)

ipra_subst profile
ipra_subst payload
ipra_subst observation

def readX : PTm 1 :=
  fstT (fstT (sndT (sndT (var 0))))

def readProfile : PTm 1 :=
  let p := sndT (sndT (var 0))
  let y := fstT (sndT (sndT p))
  let first := fstT (fstT y)
  let count := fun z => fstT (fstT z)
  let c := count first
  let u := count (sndT (fstT y))
  let other := count (sndT y)
  let rows := sndT (sndT (sndT (sndT (sndT first))))
  pairT (pairT (c+u+other) (pairT c u)) rows

theorem read_x (t a X J D y i j h U v : PTm n) :
    Γ ⊢[PRAAx] inst1 readX (observation t a X J D y i j h U v) ≐ X := by
  simp only [inst1,readX,observation,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_pair_simp

theorem read_profile (t a' X J D k r a b w M L E V i j h U v : PTm n)
    (hcu : Γ ⊢[PRAAx] le (c+u) f) :
    Γ ⊢[PRAAx] inst1 readProfile (observation t a' X J D (payload f c u k r a b w M L E V) i j h U v) ≐
      profile f c u k r a b w := by
  refine Prf.eqTrans ?_ (congrPairT (congrPairT (eq_add_of_le hcu).eqSymm (.eqRefl (pairT c u)))
    (.eqRefl (input k r a b w)))
  simp only [inst1,readProfile,observation,payload,pack,data,subst_fstT,subst_sndT,
    subst_pairT,PTm.subst_add,Syn.subst_var,Matrix.cons_val_zero]
  ipra_pair_simp

#print axioms subst_profile
#print axioms subst_payload
#print axioms subst_observation
#print axioms read_x
#print axioms read_profile

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftDiagramReader
