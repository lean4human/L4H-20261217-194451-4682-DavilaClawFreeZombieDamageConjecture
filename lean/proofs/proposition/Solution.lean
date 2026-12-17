-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target

/-!
# Davila Conjecture 22

This proof is adapted from Apache-2.0 Lean source at commit
`f756fd7a6fd9869b09ad875b9114a42b6a8d663d`.

* `D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.lean`
* `D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation.lean`

The conjecture is from Randy Davila, *The Zombie Damage Number of a Graph*,
arXiv:2607.16382v1, §7, Conjecture 22.
-/

open DavilaClawFreeTarget

section

variable {V : Type*}

@[simp] private theorem mem_damaged [Fintype V] {P : PursuitRule V} {G : SimpleGraph V}
    {C : CopStrategy P} {R : RobberStrategy G} {v : V} :
    v ∈ damaged C R ↔
      ∃ n p q, play C R n = some p ∧ play C R (n + 1) = some q ∧ p.1.robber = v := by
  classical
  simp [damaged]

private theorem canBound_of_damageNumber_le [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (P : PursuitRule V) (k : ℕ) (h : damageNumber G P ≤ k) : CanBound G P k := by
  classical
  let existsBound : ∃ n, CanBound G P n :=
    ⟨_, canBound_card G P (Classical.choice ‹Nonempty V›)⟩
  obtain ⟨C, hC⟩ := Nat.find_spec existsBound
  exact ⟨C, fun R => (hC R).trans h⟩

variable {G : SimpleGraph V}

private theorem play_succ_of_survives {P : PursuitRule V} {C : CopStrategy P}
    {R : RobberStrategy G} {n : ℕ} {p : Position V} {past : List (Position V)}
    (hs : play C R n = some (p, past)) (hc : (C.turn past p).val ≠ p.robber) :
    play C R (n + 1) =
      some (⟨(C.turn past p).val, (R.turn past p (C.turn past p).val).val⟩, p :: past) := by
  classical
  rw [play, hs]
  simp [hc]

end

private abbrev Vertex := Fin 15

private def clique : Finset Vertex := {0, 4, 5, 9, 10, 14}

private def graph : SimpleGraph Vertex where
  Adj u v := (SimpleGraph.cycleGraph 15).Adj u v ∨ (u ≠ v ∧ u ∈ clique ∧ v ∈ clique)
  symm.symm _ _ h :=
    h.elim (fun hcycle => Or.inl hcycle.symm)
      (fun ⟨hne, hu, hv⟩ => Or.inr ⟨hne.symm, hv, hu⟩)
  loopless.irrefl v h := h.elim (fun hcycle => (SimpleGraph.cycleGraph 15).loopless.irrefl v hcycle)
    (fun hclique => hclique.1 rfl)

private instance : DecidableRel graph.Adj := fun u v =>
  inferInstanceAs (Decidable ((SimpleGraph.cycleGraph 15).Adj u v ∨
    (u ≠ v ∧ u ∈ clique ∧ v ∈ clique)))

private instance (u v : Vertex) : Decidable (Move graph u v) :=
  inferInstanceAs (Decidable (u = v ∨ graph.Adj u v))

private theorem graph_connected : graph.Connected :=
  SimpleGraph.connected_cycleGraph_add_one.mono (fun _ _ h => Or.inl h)

-- The neighbors of each center are covered by a clique and a singleton.
-- For a center outside the clique the first class is also a singleton.
private theorem neighbor_cases : ∀ o v : Vertex, graph.Adj o v →
    (if o ∈ clique then v ∈ clique else v = o + 1) ∨
      v = (if o ∈ clique ∧ o.val % 5 = 0 then o + 1 else o - 1) := by
  intro o
  fin_cases o <;> decide

private theorem graph_clawFree : ClawFree graph := by
  intro o a b c hoa hob hoc hab hac hbc
  have left_adj {u v : Vertex}
      (hu : if o ∈ clique then u ∈ clique else u = o + 1)
      (hv : if o ∈ clique then v ∈ clique else v = o + 1)
      (hne : u ≠ v) : graph.Adj u v := by
    by_cases ho : o ∈ clique
    · rw [if_pos ho] at hu hv
      exact Or.inr ⟨hne, hu, hv⟩
    · rw [if_neg ho] at hu hv
      exact (hne (hu.trans hv.symm)).elim
  rcases neighbor_cases o a hoa with ha | ha <;>
    rcases neighbor_cases o b hob with hb | hb <;>
    rcases neighbor_cases o c hoc with hc | hc
  · exact Or.inl (left_adj ha hb hab)
  · exact Or.inl (left_adj ha hb hab)
  · exact Or.inr (Or.inl (left_adj ha hc hac))
  · exact (hbc (hb.trans hc.symm)).elim
  · exact Or.inr (Or.inr (left_adj hb hc hbc))
  · exact (hac (ha.trans hc.symm)).elim
  · exact (hab (ha.trans hb.symm)).elim
  · exact (hab (ha.trans hb.symm)).elim

section Ordinary

private def stationaryCop : CopStrategy (ordinary graph) where
  start := 0
  turn _ p :=
    if h : Move graph p.pursuer p.robber then ⟨p.robber, h⟩
    else ⟨p.pursuer, Or.inl rfl⟩

private theorem clique_covered : ∀ r : Vertex, r ∈ clique → Move graph 0 r := by decide

/-- Outside the clique, an edge or a pass stays in one of the three intervals. -/
private theorem move_in_interval : ∀ r s : Vertex, r ∉ clique → s ∉ clique →
    Move graph r s → r.val / 5 = s.val / 5 := by
  intro r
  fin_cases r <;> decide

private def interval (r : Vertex) : Finset Vertex :=
  Finset.univ.filter fun s => s ∉ clique ∧ s.val / 5 = r.val / 5

private theorem interval_card : ∀ r : Vertex, (interval r).card = 3 := by decide

private theorem stationary_step {R : RobberStrategy graph} {n : ℕ} {p q : Position Vertex}
    {past prior : List (Position Vertex)}
    (hp : play stationaryCop R n = some (p, past))
    (hq : play stationaryCop R (n + 1) = some (q, prior)) (hzero : p.pursuer = 0) :
    p.robber ∉ clique ∧ q.pursuer = 0 ∧ Move graph p.robber q.robber := by
  have hsafe : ¬ Move graph p.pursuer p.robber := by
    intro hc
    have hd : (stationaryCop.turn past p).val = p.robber := by simp [stationaryCop, hc]
    classical
    simp [play, hp, hd] at hq
  have hd : (stationaryCop.turn past p).val = p.pursuer := by simp [stationaryCop, hsafe]
  have hne : p.pursuer ≠ p.robber := fun he => hsafe (Or.inl he)
  have hs := play_succ_of_survives hp (hd.trans_ne hne)
  rw [hd] at hs
  have he : q = ⟨p.pursuer, (R.turn past p p.pursuer).val⟩ :=
    congrArg Prod.fst (Option.some.inj (hq.symm.trans hs))
  refine ⟨fun hm => hsafe (hzero.symm ▸ clique_covered _ hm), ?_⟩
  rw [he]
  exact ⟨hzero, (R.turn past p p.pursuer).property⟩

/-- Any round start still in play has the cop at 0 and the robber in the starting
interval or at a clique vertex. The latter position is captured on the next turn. -/
private theorem stationary_invariant (R : RobberStrategy graph) (n : ℕ)
    {p : Position Vertex} {past : List (Position Vertex)}
    (hp : play stationaryCop R n = some (p, past)) :
    p.pursuer = 0 ∧ (p.robber ∈ clique ∨ p.robber.val / 5 = (R.start 0).val / 5) := by
  induction n generalizing p past with
  | zero =>
    have h := congrArg Prod.fst (Option.some.inj hp)
    cases h
    exact ⟨rfl, Or.inr rfl⟩
  | succ n ih =>
    cases hprev : play stationaryCop R n with
    | none => simp [play, hprev] at hp
    | some prev =>
      obtain ⟨q, prior⟩ := prev
      obtain ⟨hzero, hregion⟩ := ih hprev
      obtain ⟨hq, hcop, hmove⟩ := stationary_step hprev hp hzero
      refine ⟨hcop, ?_⟩
      by_cases hclique : p.robber ∈ clique
      · exact Or.inl hclique
      · exact Or.inr ((move_in_interval q.robber p.robber hq hclique hmove).symm.trans
          (hregion.resolve_left hq))

private theorem ordinary_at_most_three : dmg graph ≤ 3 := by
  classical
  have hbound : CanBound graph (ordinary graph) 3 := by
    refine ⟨stationaryCop, fun R => ?_⟩
    rw [← interval_card (R.start 0)]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨n, ⟨p, past⟩, ⟨q, prior⟩, hp, hq, rfl⟩ := mem_damaged.mp hv
    obtain ⟨hzero, hregion⟩ := stationary_invariant R n hp
    have houtside := (stationary_step hp hq hzero).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, houtside, hregion.resolve_left houtside⟩
  unfold dmg damageNumber
  exact Nat.find_min' _ hbound

end Ordinary

section Zombie

private theorem cycle_step : ∀ c : Vertex, graph.Adj c (c + 1) := by decide

private theorem midpoint : ∀ c : Vertex,
    c ≠ c + 2 ∧ ¬ graph.Adj c (c + 2) ∧ graph.Adj (c + 1) (c + 2) ∧
      ∀ d, graph.Adj c d → graph.Adj d (c + 2) → d = c + 1 := by
  intro c
  fin_cases c <;> decide

private theorem forced_step {c d : Vertex} (h : (zombie graph graph_connected).legal c (c + 2) d) :
    d = c + 1 := by
  obtain ⟨hne, hnonadj, hmid, hunique⟩ := midpoint c
  have hd2 : graph.dist c (c + 2) = 2 := by
    have hlow := graph_connected.one_lt_dist_of_ne_of_not_adj hne hnonadj
    have hu := graph.dist_le (.cons (cycle_step c) (.cons hmid .nil))
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hu
    omega
  rcases h with ⟨he, _⟩ | ⟨_, hcd, hd⟩
  · exact (hne he).elim
  · rw [hd2] at hd
    exact hunique d hcd (SimpleGraph.dist_eq_one_iff_adj.mp hd)

private def runningRobber : RobberStrategy graph where
  start c := c + 2
  turn _ p _ := ⟨p.robber + 1, Or.inr (cycle_step p.robber)⟩

private def advance (c : Vertex) : ℕ → Vertex
  | 0 => c
  | n + 1 => advance c n + 1

private theorem orbit_surjective : ∀ c r : Vertex, ∃ n : Fin 15, advance c n.val + 2 = r := by
  suffices hoffset : ∀ c r : Vertex, advance c (r - (c + 2)).val + 2 = r by
    intro c r
    exact ⟨r - (c + 2), hoffset c r⟩
  intro c
  fin_cases c <;> decide

private theorem zombie_play (C : CopStrategy (zombie graph graph_connected)) (n : ℕ) :
    ∃ past, play C runningRobber n =
      some (⟨advance C.start n, advance C.start n + 2⟩, past) := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨past, hp⟩ := ih
    let c := advance C.start n
    let p : Position Vertex := ⟨c, c + 2⟩
    have hd : (C.turn past p).val = c + 1 := forced_step (C.turn past p).property
    have hne : c + 1 ≠ c + 2 := graph.ne_of_adj (midpoint c).2.2.1
    have hs := play_succ_of_survives hp (hd.trans_ne hne)
    refine ⟨p :: past, ?_⟩
    change play C runningRobber (n + 1) = some (⟨c + 1, c + 1 + 2⟩, p :: past)
    change play C runningRobber (n + 1) =
      some (⟨(C.turn past p).val, c + 2 + 1⟩, p :: past) at hs
    rwa [hd, add_right_comm c 2 1] at hs

private theorem zombie_damages_all (C : CopStrategy (zombie graph graph_connected)) :
    damaged C runningRobber = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro v
  obtain ⟨n, hn⟩ := orbit_surjective C.start v
  obtain ⟨past, hp⟩ := zombie_play C n.val
  obtain ⟨prior, hq⟩ := zombie_play C (n.val + 1)
  exact mem_damaged.mpr ⟨n.val, _, _, hp, hq, hn⟩

private theorem zombie_eq_fifteen : zdmg graph graph_connected = 15 := by
  classical
  have hle : zdmg graph graph_connected ≤ Fintype.card Vertex := by
    unfold zdmg damageNumber
    exact Nat.find_min' _ (canBound_card graph (zombie graph graph_connected) 0)
  have ⟨C, hC⟩ := canBound_of_damageNumber_le graph (zombie graph graph_connected) _ le_rfl
  have hlo := hC runningRobber
  rw [zombie_damages_all C, Finset.card_univ] at hlo
  exact le_antisymm hle hlo

end Zombie

/-- The witness has zombie damage fifteen and ordinary damage at most three. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  unfold wishpool_target_prop
  intro h
  have hbound := h Vertex graph graph_connected graph_clawFree
  rw [zombie_eq_fifteen] at hbound
  have hcop := ordinary_at_most_three
  omega
