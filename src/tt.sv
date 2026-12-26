`default_nettype none
// streaming-ready-quad-v1. All host and protocol inputs are sampled by clk.
// CSn ui0, SCK ui1, MOSI lanes0..3 ui2/5/6/7, raw inputs ui3/4.
// MISO lanes0..3 uo0..3, READY uo4, BUSY uo5; protocol outputs uio0..2.
// This introduces no asynchronous clock domain or electrical timing claim.
module tt_um_pinwheel_streaming_ready_d2(
  input wire [7:0] ui_in, output wire [7:0] uo_out,
  input wire [7:0] uio_in, output wire [7:0] uio_out, output wire [7:0] uio_oe,
  input wire ena, input wire clk, input wire rst_n
);
  wire active = ena && rst_n;
  wire [3:0] miso;
  wire ready, busy;
  wire [2:0] levels, enabled;
  pinwheel_streaming_ready_quad_d2 engine(
    .clk(clk), .initialize(!active), .csn(ui_in[0]), .sck(ui_in[1]),
    .mosi({ui_in[7:5], ui_in[2]}), .raw_inputs(ui_in[4:3]),
    .miso(miso), .ready(ready), .busy(busy), .levels(levels), .enabled(enabled)
  );
  assign uo_out = active ? {2'b0, busy, ready, miso} : 8'b0;
  assign uio_out = active ? {5'b0, levels} : 8'b0;
  assign uio_oe = active ? {5'b0, enabled} : 8'b0;
  wire _unused = &{uio_in, 1'b0};
endmodule
`default_nettype wire
