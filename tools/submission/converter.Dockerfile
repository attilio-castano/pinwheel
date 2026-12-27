# The custom_gds action uses the Ubuntu 24.04 amd64 package.
# Supply only the verified .deb as the build context.
FROM ubuntu:24.04@sha256:2198e4c65076e9cb0b3d695219df667c0e3b0072da64ca3c2648aca17dcecaf5
COPY klayout_0.30.12-1_ubuntu24.04_amd64.deb /tmp/klayout.deb
RUN echo '23480767fec91bc9a15e075a9bd6906ba85cd7fdda8b4040dde4ffc95c26a742  /tmp/klayout.deb' | sha256sum -c -
RUN apt-get update -qq && DEBIAN_FRONTEND=noninteractive apt-get install -y -qq /tmp/klayout.deb
RUN command -v strm2oas && klayout -v
