import Mathlib

variable {V : Type*}

def DavilaClawFreeTarget.Move
    (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v

/-- A rule specifies legal pursuer moves and supplies one at every position. -/
structure DavilaClawFreeTarget.PursuitRule (V : Type*) where
  legal : V → V → V → Prop
  total : ∀ c r, ∃ d, legal c r d

def DavilaClawFreeTarget.ordinary (G : SimpleGraph V) :
    DavilaClawFreeTarget.PursuitRule V where
  legal c _ d := DavilaClawFreeTarget.Move G c d
  total c _ := ⟨c, Or.inl rfl⟩

/-- At coincidence the capture is immediate. At distinct vertices the zombie must
take an edge that decreases the distance by one. -/
def DavilaClawFreeTarget.zombie
    (G : SimpleGraph V) (hG : G.Connected) :
    DavilaClawFreeTarget.PursuitRule V where
  legal c r d :=
    (c = r ∧ d = r) ∨ (c ≠ r ∧ G.Adj c d ∧ G.dist d r = G.dist c r - 1)
  total c r := by
    by_cases h : c = r
    · exact ⟨r, Or.inl ⟨h, rfl⟩⟩
    obtain ⟨p, hp⟩ := (hG c r).exists_walk_length_eq_dist
    cases p with
    | nil => exact (h rfl).elim
    | cons e q =>
      refine ⟨_, Or.inr ⟨h, e, ?_⟩⟩
      have hq := G.dist_le q
      have ht := e.reachable.dist_triangle_left r
      have he : G.dist _ _ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr e
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega

structure DavilaClawFreeTarget.Position (V : Type*) where
  pursuer : V
  robber : V

/-- Previous round starts in reverse order, followed separately by the current
position. Consecutive positions record both moves of each completed round. -/
structure DavilaClawFreeTarget.CopStrategy
    (P : DavilaClawFreeTarget.PursuitRule V) where
  start : V
  turn : List (DavilaClawFreeTarget.Position V) →
    (p : DavilaClawFreeTarget.Position V) →
    {d // P.legal p.pursuer p.robber d}

structure DavilaClawFreeTarget.RobberStrategy (G : SimpleGraph V) where
  start : V → V
  turn : List (DavilaClawFreeTarget.Position V) →
    (p : DavilaClawFreeTarget.Position V) → V →
    {s // DavilaClawFreeTarget.Move G p.robber s}

abbrev DavilaClawFreeTarget.History (V : Type*) :=
  DavilaClawFreeTarget.Position V ×
    List (DavilaClawFreeTarget.Position V)

/-- A captured play stays terminal. A successful round appends the previous
position to the history only after the robber completes a legal move. -/
noncomputable def DavilaClawFreeTarget.play
    {P : DavilaClawFreeTarget.PursuitRule V} {G : SimpleGraph V}
    (C : DavilaClawFreeTarget.CopStrategy P)
    (R : DavilaClawFreeTarget.RobberStrategy G) :
    ℕ → Option (DavilaClawFreeTarget.History V)
  | 0 => some (⟨C.start, R.start C.start⟩, [])
  | n + 1 => by
    classical
    exact (DavilaClawFreeTarget.play C R n).bind fun (p, past) =>
      let d := (C.turn past p).val
      if d = p.robber then none
      else some (⟨d, (R.turn past p d).val⟩, p :: past)

/-- All scored departure vertices on the play, including plays of infinite duration. -/
noncomputable def DavilaClawFreeTarget.damaged [Fintype V]
    {P : DavilaClawFreeTarget.PursuitRule V} {G : SimpleGraph V}
    (C : DavilaClawFreeTarget.CopStrategy P)
    (R : DavilaClawFreeTarget.RobberStrategy G) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    ∃ n p q, DavilaClawFreeTarget.play C R n = some p ∧
      DavilaClawFreeTarget.play C R (n + 1) = some q ∧ p.1.robber = v

def DavilaClawFreeTarget.CanBound [Fintype V]
    (G : SimpleGraph V) (P : DavilaClawFreeTarget.PursuitRule V) (k : ℕ) : Prop :=
  ∃ C : DavilaClawFreeTarget.CopStrategy P,
    ∀ R : DavilaClawFreeTarget.RobberStrategy G,
      (DavilaClawFreeTarget.damaged C R).card ≤ k

theorem DavilaClawFreeTarget.canBound_card [Fintype V]
    (G : SimpleGraph V) (P : DavilaClawFreeTarget.PursuitRule V) (v : V) :
    DavilaClawFreeTarget.CanBound G P (Fintype.card V) := by
  classical
  refine ⟨⟨v, fun _ p => ⟨(P.total p.pursuer p.robber).choose,
    (P.total p.pursuer p.robber).choose_spec⟩⟩, fun R => ?_⟩
  exact Finset.card_le_univ _

/-- The least uniform bound that a pursuer strategy can guarantee. -/
noncomputable def DavilaClawFreeTarget.damageNumber [Fintype V]
    (G : SimpleGraph V) (P : DavilaClawFreeTarget.PursuitRule V)
    [Nonempty V] : ℕ := by
  classical
  exact Nat.find ⟨Fintype.card V,
    DavilaClawFreeTarget.canBound_card G P (Classical.choice ‹Nonempty V›)⟩

noncomputable def DavilaClawFreeTarget.dmg [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : ℕ :=
  DavilaClawFreeTarget.damageNumber G
    (DavilaClawFreeTarget.ordinary G)

noncomputable def DavilaClawFreeTarget.zdmg [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.Connected) : ℕ :=
  DavilaClawFreeTarget.damageNumber G
    (DavilaClawFreeTarget.zombie G hG)

/-- A claw is a center with three distinct, pairwise nonadjacent neighbors. -/
def DavilaClawFreeTarget.ClawFree
    {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ o a b c, G.Adj o a → G.Adj o b → G.Adj o c →
    a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- Davila's conjectured four-to-one bound on finite connected claw-free graphs. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (hG : G.Connected),
    DavilaClawFreeTarget.ClawFree G →
      DavilaClawFreeTarget.zdmg G hG ≤
        4 * DavilaClawFreeTarget.dmg G

