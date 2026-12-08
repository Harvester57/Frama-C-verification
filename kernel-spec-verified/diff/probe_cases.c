/* Part D anchor: the probe-created dependency-graph properties of Part D.1
   are IPOther properties attached to the three statements of
   diff_graph_anchor, so that a False_if_reachable status gets the
   (verifiable) reachability hypothesis of a statement of a non-main
   function: statement 1 never reached-tried, statement 2 reachable
   (True), statement 3 reachability unknown. */
int diff_graph_sink;

void diff_graph_anchor(int x) {
  diff_graph_sink = x;
  diff_graph_sink = x + 1;
  diff_graph_sink = x + 2;
}
